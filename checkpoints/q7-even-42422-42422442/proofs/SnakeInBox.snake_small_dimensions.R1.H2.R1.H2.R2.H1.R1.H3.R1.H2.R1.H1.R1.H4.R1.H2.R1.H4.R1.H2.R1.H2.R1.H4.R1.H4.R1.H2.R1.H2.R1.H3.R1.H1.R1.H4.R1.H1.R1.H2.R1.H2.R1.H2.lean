import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1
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
private def s36391 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3547567) (lf 1130533262801600592) (lf 57349)) (node (lf 90673421238059478307651620) (lf 1008918477656555596) (lf 135253084520516) (lf 90673421238059478307651620)) (node (lf 1044949476249747652) (lf 9372062976718496792620) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 7449976939) (lf 1135019264605585484) (lf 7449976939) (lf 7449976939))) (node (node (lf 1122439) (lf 3473789) (lf 891813890416492552) (lf 1122439)) (node (lf 99517816152213) (lf 1144031964036055126) (lf 99517816152213) (lf 99517816152213)) (node (lf 15101206729) (lf 1144046258425413678) (lf 15101206729) (lf 15101206729)) (node (lf 132506990739664) (lf 9372081019704308629600) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 5704687637) (lf 94568939421740) (lf 8560181040999756775438) (lf 5704687637)) (node (lf 1564843) (lf 9371765731446508404766) (lf 1564843) (lf 1564843)) (node (lf 2056415) (lf 9371810780636921724982) (lf 2056415) (lf 2056415)) (node (lf 9372063017957162926262) (lf 1044920335231418382) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 1400995) (lf 100061195821110) (lf 108862657576996) (lf 1400995)) (node (lf 1614019) (lf 7379508371979579588652) (lf 1614019) (lf 1614019)) (node (lf 8929278100447367282850) (lf 1008911876090396736) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3293449) (lf 1098968479434702884) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1597579) (lf 3178833) (lf 1130534364192292972) (lf 1597579)) (node (lf 61026184060967) (lf 13086916686) (lf 61026184060967) (lf 61026184060967)) (node (lf 44535388872717) (lf 9371765740242601426990) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507057873069) (lf 136347495596110) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 5167751181) (lf 783713201077731358) (lf 108860778528776) (lf 5167751181)) (node (lf 9002857884217955877012) (lf 138554572562556) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 7986667591) (lf 1080969475765305396) (lf 7986667591) (lf 7986667591)) (node (lf 66528305913909) (lf 936833943771676680) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 100615985488019) (lf 900815587817930787) (lf 828753600833699860) (lf 100615985488019)) (node (lf 499765) (lf 9150485867354883948574) (lf 499765) (lf 499765)) (node (lf 8389369933) (lf 1116992771199713334) (lf 8389369933) (lf 8389369933)) (node (lf 136905574121656) (lf 81372115238932) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 1368103) (lf 105558351306816) (lf 130853024677926) (lf 1368103)) (node (lf 918844288368394372) (lf 7379562415175108132908) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15906676933) (lf 1144046259633373248) (lf 15906676933) (lf 15906676933)) (node (lf 3408159) (lf 107762541953072) (lf 3408159) (lf 3408159)))) (node (node (node (lf 10000343173) (lf 3408225) (lf 16846340214) (lf 10000343173)) (node (lf 855780147877691534) (lf 139646433083459) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 130305886822541) (lf 9298059828740921819182) (lf 130305886822541) (lf 130305886822541)) (node (lf 8855504637150434525356) (lf 1144050653250650190) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10671480971) (lf 89620801552414) (lf 828752500785184780) (lf 10671480971)) (node (lf 135801968418967) (lf 8264916051025648255006) (lf 135801968418967) (lf 135801968418967)) (node (lf 1108003719927611542) (lf 98961684283444) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1135041812513980596) (lf 747682759690207244) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 172041) (lf 131954482987054) (lf 9003074038853966594068) (lf 172041)) (node (lf 8523358271) (lf 1144001175227056158) (lf 8523358271) (lf 8523358271)) (node (lf 6375989279) (lf 9298167919530025418806) (lf 6375989279) (lf 6375989279)) (node (lf 1139548161054703836) (lf 1130538756333289492) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 15637733541) (lf 1144019866924638272) (lf 13959299120) (lf 15637733541)) (node (lf 8486466154191170060422) (lf 918828887218683948) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040927463) (lf 1144024264971239496) (lf 16040927463) (lf 16040927463)) (node (lf 3375405) (lf 134152767889524) (lf 3375405) (lf 3375405)))) (node (node (node (lf 2617368583) (lf 3285391) (lf 7231799291609604079624) (lf 2617368583)) (node (lf 16308936883) (lf 138549404860500) (lf 16308936883) (lf 16308936883)) (node (lf 1712209) (lf 963865983540953134) (lf 1712209) (lf 1712209)) (node (lf 140203773452463) (lf 1144052852273938516) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1712269) (lf 1135014319085289502) (lf 675618012652552206) (lf 1712269)) (node (lf 12953526453) (lf 7379508364282998194206) (lf 12953526453) (lf 12953526453)) (node (lf 8120967241) (lf 9298122882434240004148) (lf 8120967241) (lf 8120967241)) (node (lf 140204444672231) (lf 1107970729880502284) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 12819095703) (lf 963869287243235380) (lf 12349259798) (lf 12819095703)) (node (lf 17114325151) (lf 1117024659587399710) (lf 17114325151) (lf 17114325151)) (node (lf 843843) (lf 918839882334961728) (lf 843843) (lf 843843)) (node (lf 9408965512754617893054) (lf 1130538756467507222) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 11745468587) (lf 1117002669690388552) (lf 16510287990) (lf 11745468587)) (node (lf 7047028805) (lf 131952938745900) (lf 7047028805) (lf 7047028805)) (node (lf 1621361843598311496) (lf 1117024662405972040) (lf 1621361843598311496) (lf 1621361843598311496)) (node (lf 3522869) (lf 13154607172) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293509) (lf 1130537660848177232) (lf 77978150488493595035746308)) (node (lf 130304812884133) (lf 131955086164035) (lf 8707908146763358076998) (lf 130304812884133)) (node (lf 1044949476249747592) (lf 7896017207143898185774) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16040943819) (lf 9150593979034708475980) (lf 16040943819) (lf 16040943819))) (node (node (lf 1646729) (lf 3383707) (lf 12349145096) (lf 1646729)) (node (lf 103916265447573) (lf 131956429316192) (lf 103916265447573) (lf 103916265447573)) (node (lf 102158438002440724053245970) (lf 7084369478396991160372) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7852679219) (lf 9372081032898448162936) (lf 7852679219) (lf 7852679219))) (node (node (lf 12080816274) (lf 1008900880973979692) (lf 129751902421006) (lf 12080816274)) (node (lf 1466523) (lf 7896071241543333707806) (lf 1466523) (lf 1466523)) (node (lf 1728667) (lf 8265042165009354391606) (lf 1728667) (lf 1728667)) (node (lf 8121147509) (lf 1130534357884059662) (lf 8121147509) (lf 8121147509))) (node (node (lf 10773348923200854310916) (lf 1008913531129298998) (lf 936839987327270950) (lf 10773348923200854310916)) (node (lf 1613893) (lf 1080962878158569516) (lf 1613893) (lf 1613893)) (node (lf 7047258149) (lf 1144019866924777536) (lf 7047258149) (lf 7047258149)) (node (lf 3326221) (lf 91269867372582) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1089541) (lf 3293523) (lf 16846258284) (lf 1089541)) (node (lf 34637770711055) (lf 117660831105102) (lf 34637770711055) (lf 34637770711055)) (node (lf 100344827885064449117683724) (lf 7896071250339426730030) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 139104396091621) (lf 131955757334606) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 11610988677) (lf 819741998096760862) (lf 8707908112678497615880) (lf 11610988677)) (node (lf 65424633258007) (lf 1135043456478969976) (lf 65424633258007) (lf 65424633258007)) (node (lf 65426781003799) (lf 7527172400960118521908) (lf 65426781003799) (lf 65426781003799)) (node (lf 112434528969722038816768052) (lf 1071941932593037320) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 118208171532423) (lf 918829992434565166) (lf 12349243412) (lf 118208171532423)) (node (lf 1024061) (lf 918821191039942686) (lf 1024061) (lf 1024061)) (node (lf 16980386013) (lf 1008906378532257846) (lf 16980386013) (lf 16980386013)) (node (lf 1007723) (lf 1130511268542185492) (lf 1007723) (lf 1007723))) (node (node (lf 10847144907794593103878) (lf 107215269298240) (lf 130854232637488) (lf 10847144907794593103878)) (node (lf 1630279) (lf 1080969475228434476) (lf 1630279) (lf 1630279)) (node (lf 15369543845) (lf 918844280381472840) (lf 15369543845) (lf 15369543845)) (node (lf 3522847) (lf 127553751547952) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11074117765) (lf 3162467) (lf 7231763262812585050120) (lf 11074117765)) (node (lf 1071961176664227982) (lf 117653516222531) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8707854109071898132620) (lf 8265060175009817395246) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1957999) (lf 1117010363385823316) (lf 1957999) (lf 1957999))) (node (node (lf 11745353871) (lf 963857187447791646) (lf 9395634188) (lf 11745353871)) (node (lf 7010591510958326464662) (lf 6715398556030482104350) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8120885333) (lf 1116991671688085556) (lf 8120885333) (lf 8120885333)) (node (lf 69827109511255) (lf 882790748511567884) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1269899) (lf 1144009973803499566) (lf 738672805482364950) (lf 1269899)) (node (lf 4228243487) (lf 1116979577060229150) (lf 4228243487) (lf 4228243487)) (node (lf 15101321375) (lf 9298276005921082507318) (lf 15101321375) (lf 15101321375)) (node (lf 9335178535360133824700) (lf 85222217875478) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 12416491657) (lf 918844288233209928) (lf 891820490707484740) (lf 12416491657)) (node (lf 4899528773) (lf 9150503889449974857772) (lf 4899528773) (lf 4899528773)) (node (lf 16577847527) (lf 1117002666804412488) (lf 16577847527) (lf 16577847527)) (node (lf 3457327) (lf 891820488761327684) (lf 3457327) (lf 3457327)))) (node (node (node (lf 4765048839) (lf 3277173) (lf 82472499068936) (lf 4765048839)) (node (lf 8929043885775664726162) (lf 139648916504660) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 53331750395977) (lf 1135002771931168814) (lf 53331750395977) (lf 53331750395977)) (node (lf 1144046262788374702) (lf 9371954913417183887446) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 10134659219) (lf 783720896249823267) (lf 7674593210272011567118) (lf 10134659219)) (node (lf 1116998273120780468) (lf 8264952079822667284510) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 778333) (lf 9371954894725486215220) (lf 778333) (lf 778333)) (node (lf 136905775440055) (lf 698139315632504846) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 1581215) (lf 1008913530995081268) (lf 114359276273686) (lf 1581215)) (node (lf 1441187619047702576) (lf 9372062969021915398174) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1990885) (lf 1080976073640476736) (lf 1990885) (lf 1990885)) (node (lf 3219847) (lf 747687708499165220) (lf 3219847) (lf 3219847))) (node (node (lf 15772016811) (lf 1135017065582231619) (lf 8781541999571487998020) (lf 15772016811)) (node (lf 5436416009) (lf 1080981569856520236) (lf 5436416009) (lf 5436416009)) (node (lf 16712016103) (lf 9372081006510169096264) (lf 16712016103) (lf 16712016103)) (node (lf 3506487) (lf 1044943975603830854) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1335429) (lf 3293511) (lf 1062977065811017832) (lf 1335429)) (node (lf 1062944631225090188) (lf 1117004870861127756) (lf 127557308317776) (lf 1062944631225090188)) (node (lf 5302214667) (lf 7084369475098456277038) (lf 5302214667) (lf 5302214667)) (node (lf 68726792478797) (lf 1135039061183922252) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 13624254603) (lf 3506559) (lf 8781532959386884407304) (lf 13624254603)) (node (lf 134702591025301) (lf 1135030262339436640) (lf 134702591025301) (lf 134702591025301)) (node (lf 64327135158293) (lf 8264961099116549947444) (lf 64327135158293) (lf 64327135158293)) (node (lf 16443662547) (lf 698134917183275016) (lf 16443662547) (lf 16443662547))) (node (node (lf 1237015) (lf 1116987276527599660) (lf 7231799298206673846292) (lf 1237015)) (node (lf 2056347) (lf 9298023791147809767454) (lf 2056347) (lf 2056347)) (node (lf 1810525) (lf 918834385179476022) (lf 1810525) (lf 1810525)) (node (lf 136905775554745) (lf 10403037198) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 15369347237) (lf 1135007169977540662) (lf 1098979475289178150) (lf 15369347237)) (node (lf 97926681079912863791333380) (lf 7084369473998944649260) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852564549) (lf 9298122889031309770816) (lf 7852564549) (lf 7852564549)) (node (lf 3424537) (lf 936839992360697894) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4630585349) (lf 3359067) (lf 1130538762373087342) (lf 4630585349)) (node (lf 91277957943850287122169870) (lf 16107724878) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 130305886871749) (lf 9298023799943902789678) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104396091565) (lf 131956428505166) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 918828891447050372) (lf 878307491057238046) (lf 135249057988616) (lf 918828891447050372)) (node (lf 11437512784544503578646) (lf 1144052852273938499) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 118211661586583) (lf 1080973873811882036) (lf 118211661586583) (lf 118211661586583)) (node (lf 139104933028069) (lf 698136016963354636) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 963857191810515078) (lf 95663149137955) (lf 8707745989688981749780) (lf 963857191810515078)) (node (lf 12685058221) (lf 9298077834343338311710) (lf 12685058221) (lf 12685058221)) (node (lf 6510338135) (lf 1144014369366638646) (lf 6510338135) (lf 6510338135)) (node (lf 2056427) (lf 1044920335634071572) (lf 2056427) (lf 2056427))) (node (node (lf 15503581351) (lf 1008911876090257472) (lf 891820483057057840) (lf 15503581351)) (node (lf 98531217785703672605851654) (lf 900814488709169196) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7047274567) (lf 9298077857433082495048) (lf 7047274567) (lf 7047274567)) (node (lf 3309861) (lf 1269808) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13221798021) (lf 3211625) (lf 6124985639985762959368) (lf 13221798021)) (node (lf 167130062790702) (lf 123158389325908) (lf 167130062790702) (lf 167130062790702)) (node (lf 44535523106831) (lf 9371864819434403758126) (lf 44535523106831) (lf 44535523106831)) (node (lf 69826438291503) (lf 1117015860944044116) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 9597722761) (lf 131952335372318) (lf 8560172032700990390284) (lf 9597722761)) (node (lf 9076653869361651826838) (lf 783713202218582046) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 794711) (lf 1008905279020630068) (lf 794711) (lf 794711)) (node (lf 69826975260727) (lf 1130517865075179532) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 156136825651212) (lf 900818892459933748) (lf 7305658333195195957270) (lf 156136825651212)) (node (lf 12953575599) (lf 1080981568916996126) (lf 12953575599) (lf 12953575599)) (node (lf 1843297) (lf 900825483825446976) (lf 1843297) (lf 1843297)) (node (lf 14093884496544902398014) (lf 891797948437413910) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 101166211170440) (lf 109956800512035) (lf 936857586492899398) (lf 101166211170440)) (node (lf 57729796874311) (lf 963864884029276204) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577781927) (lf 1080981571735568456) (lf 16577781927) (lf 16577781927)) (node (lf 3244337) (lf 1044942876092203076) (lf 3244337) (lf 3244337)))) (node (node (node (lf 11208351879) (lf 3342711) (lf 91268592222216) (lf 11208351879)) (node (lf 64324987297813) (lf 1008923977362178134) (lf 64324987297813) (lf 64324987297813)) (node (lf 1513262256791060552) (lf 9150548926545760272430) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 132507192107217) (lf 9298276023513268551766) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 14161207443) (lf 819749701120606252) (lf 9529851918) (lf 14161207443)) (node (lf 417835) (lf 7084369466302363254814) (lf 417835) (lf 417835)) (node (lf 12765696389844770111562) (lf 9372080995515052818484) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 135805995245751) (lf 85221681004558) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 15033958558) (lf 1144013272338382900) (lf 134150485868566) (lf 15033958558)) (node (lf 175926223011888) (lf 7527055302971760164908) (lf 175926223011888) (lf 175926223011888)) (node (lf 1990887) (lf 105558754050112) (lf 1990887) (lf 1990887)) (node (lf 3326211) (lf 138001058660388) (lf 3326211) (lf 3326211))) (node (node (lf 26941055131685) (lf 1144024269602144328) (lf 8781587035567761784900) (lf 26941055131685)) (node (lf 128106595147973) (lf 1080987067414741036) (lf 128106595147973) (lf 128106595147973)) (node (lf 136904835899593) (lf 131955086180428) (lf 136904835899593) (lf 136904835899593)) (node (lf 3506491) (lf 1130534361642156102) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1335431) (lf 3539277) (lf 1108013062084804712) (lf 1335431)) (node (lf 1433647) (lf 1144026466477916236) (lf 1433647) (lf 1433647)) (node (lf 1053954476615417994) (lf 7896026214343152943150) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 68726792233005) (lf 9372081008709192351820) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 3020005387) (lf 136350381572163) (lf 7674737322161552801800) (lf 3020005387)) (node (lf 6936804533563976614036) (lf 1144037459110920259) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 7852433429) (lf 7379562419573154644020) (lf 7852433429) (lf 7852433429)) (node (lf 2007157) (lf 85221278351368) (lf 2007157) (lf 2007157))) (node (node (lf 5838725143) (lf 810743601377476654) (lf 9002686729286012026900) (lf 5838725143)) (node (lf 4362575917) (lf 900806792530427934) (lf 4362575917) (lf 4362575917)) (node (lf 794717) (lf 100061195911222) (lf 794717) (lf 794717)) (node (lf 1121531563521933496) (lf 738675560972320788) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 99517413499013) (lf 900825483422752832) (lf 8560226090190170095654) (lf 99517413499013)) (node (lf 112713432342661) (lf 8264961094718503436332) (lf 112713432342661) (lf 112713432342661)) (node (lf 16443580645) (lf 9298167925027583557696) (lf 16443580645) (lf 16443580645)) (node (lf 3473693) (lf 1098969578946330662) (lf 3473693) (lf 3473693)))) (node (node (node (lf 2483200005) (lf 3490139) (lf 1130538762775740532) (lf 2483200005)) (node (lf 131403384971407) (lf 136352529055822) (lf 131403384971407) (lf 131403384971407)) (node (lf 114912724033677) (lf 7896107279136445759534) (lf 114912724033677) (lf 114912724033677)) (node (lf 130307497500845) (lf 136355548954702) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 43432789794823) (lf 918823944785068062) (lf 7231790286609372577804) (lf 43432789794823)) (node (lf 135802102669479) (lf 7527046288075924013086) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804116066455) (lf 918833285667848244) (lf 135804116066455) (lf 135804116066455)) (node (lf 1135043461982863588) (lf 698140415009931276) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 7896026205551422750854) (lf 1008901984982138926) (lf 8560181044298291658772) (lf 7896026205551422750854)) (node (lf 1564735) (lf 1008893184392675358) (lf 1564735) (lf 1564735)) (node (lf 6376054863) (lf 9298122883533751631926) (lf 6376054863) (lf 6376054863)) (node (lf 14020088513050675216444) (lf 1071941933398343700) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 127005875364007) (lf 1116998271643877440) (lf 936857579513495600) (lf 127005875364007)) (node (lf 127008023044231) (lf 1080973873275011116) (lf 127008023044231) (lf 127008023044231)) (node (lf 7449927719) (lf 1008916274136858696) (lf 7449927719) (lf 7449927719)) (node (lf 3227943) (lf 114361558589520) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1543577607) (lf 3195245) (lf 8559955857719852957704) (lf 1543577607)) (node (lf 7717969971) (lf 136347495596067) (lf 7717969971) (lf 7717969971)) (node (lf 100949364644900102929465414) (lf 131953072914478) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 140203907735783) (lf 138554572243028) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 14026924169) (lf 1116979577060089886) (lf 5534689832924518449166) (lf 14026924169)) (node (lf 136901614297269) (lf 9150368773764572102686) (lf 136901614297269) (lf 136901614297269)) (node (lf 8120967253) (lf 1144013269855010868) (lf 8120967253) (lf 8120967253)) (node (lf 113038991888536552793096246) (lf 1071941932861472780) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 1288081174635470870) (lf 98966985883700) (lf 1071939182068629526) (lf 1288081174635470870)) (node (lf 12819292319) (lf 1080987066475216926) (lf 12819292319) (lf 12819292319)) (node (lf 15101305041) (lf 1080973874617188416) (lf 15101305041) (lf 15101305041)) (node (lf 1148555360443678942) (lf 1071941933532561430) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 127555698196616) (lf 963880284506996808) (lf 13960151120) (lf 127555698196616)) (node (lf 57729259986953) (lf 1135001672419491884) (lf 57729259986953) (lf 57729259986953)) (node (lf 13282196222757368004680) (lf 1080987069293789256) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3375413) (lf 1098986071620747332) (lf 3375413) (lf 3375413)))) (node (node (node (lf 13356032135) (lf 3375485) (lf 936823494652854280) (lf 13356032135)) (node (lf 11363716799950764670996) (lf 1117010363385823299) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 132506252353741) (lf 9298167915131978907694) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507124990184) (lf 1135039062526099552) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 5704425491) (lf 918828892922937388) (lf 7674728318260832927758) (lf 5704425491)) (node (lf 1548459) (lf 7896026205547059920926) (lf 1548459) (lf 1548459)) (node (lf 2056413) (lf 8265006136212335362102) (lf 2056413) (lf 2056413)) (node (lf 9372063017957968363734) (lf 891797947900542990) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 352291) (lf 900819991971561526) (lf 101166076002340) (lf 352291)) (node (lf 565315) (lf 1080959579623637036) (lf 565315) (lf 565315)) (node (lf 1925315) (lf 1116998268757852224) (lf 1925315) (lf 1925315)) (node (lf 3547567) (lf 1044925283906158628) (lf 3547567) (lf 3547567))) (node (node (lf 59926672416805) (lf 112155823800387) (lf 8781695121958818873412) (lf 59926672416805)) (node (lf 128106595147913) (lf 1117024660526923820) (lf 128106595147913) (lf 128106595147913)) (node (lf 16712081641) (lf 963882476215369804) (lf 16712081641) (lf 16712081641)) (node (lf 3408193) (lf 13288824902) (lf 3408193) (lf 3408193)))))) (node (node (node (node (node (lf 90117) (lf 3178821) (lf 1071971070926241872) (lf 90117)) (node (lf 90673421238059478307651596) (lf 1008918473160097859) (lf 8560226107782356140102) (lf 90673421238059478307651596)) (node (lf 936859236700815496) (lf 7379508373079091216430) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16040960235) (lf 1144026463994544204) (lf 16040960235) (lf 16040960235))) (node (node (lf 1122437) (lf 3506557) (lf 936849886690279432) (lf 1122437)) (node (lf 134702322573477) (lf 1144031966183538774) (lf 134702322573477) (lf 134702322573477)) (node (lf 16174948553) (lf 9298276001523035996206) (lf 16174948553) (lf 16174948553)) (node (lf 1990771) (lf 1135043461646352504) (lf 1990771) (lf 1990771))) (node (node (lf 5704687637) (lf 963864889196724268) (lf 8560226076996030562318) (lf 5704687637)) (node (lf 1564827) (lf 7379562407478526738462) (lf 1564827) (lf 1564827)) (node (lf 1826971) (lf 900819986267308086) (lf 1826971) (lf 1826971)) (node (lf 9372058511608756486326) (lf 1062934733740933134) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1466531) (lf 963870386754863158) (lf 114360215797796) (lf 1466531)) (node (lf 1630403) (lf 7527082324569524437036) (lf 1630403) (lf 1630403)) (node (lf 7315726437) (lf 131954280923200) (lf 7315726437) (lf 7315726437)) (node (lf 3326217) (lf 1107975678689460260) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1335443) (lf 3211601) (lf 1099008061853302892) (lf 1335443)) (node (lf 61026184060943) (lf 117653516173347) (lf 61026184060943) (lf 61026184060943)) (node (lf 59928820162573) (lf 7379562416274619760686) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104127639757) (lf 138546787287118) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 9887797121270128132100) (lf 810737553727979550) (lf 8560226073697495678984) (lf 9887797121270128132100)) (node (lf 9002857885867424645268) (lf 138554572824700) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5839052823) (lf 9150449850652492824628) (lf 5839052823) (lf 5839052823)) (node (lf 68727329300533) (lf 1130517864806744072) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 118208171532435) (lf 900815593925050414) (lf 91269397528596) (lf 118208171532435)) (node (lf 8389107765) (lf 9298059819944828796958) (lf 8389107765) (lf 8389107765)) (node (lf 761933) (lf 1135007169977630774) (lf 761933) (lf 761933)) (node (lf 1024123) (lf 101165472841748) (lf 1024123) (lf 1024123))) (node (node (lf 30239724199943) (lf 107215269249088) (lf 107764488110128) (lf 30239724199943)) (node (lf 8412634141899923931268) (lf 864785692092792876) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906676901) (lf 9298276011418640646208) (lf 15906676901) (lf 15906676901)) (node (lf 3440927) (lf 108862053597232) (lf 3440927) (lf 3440927)))) (node (node (node (lf 11074084997) (lf 3490145) (lf 5460866824533992112136) (lf 11074084997)) (node (lf 1071961176664260774) (lf 139651063988302) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8707854109071898132676) (lf 9371846805035894243374) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9298240007368015970476) (lf 1144052852273938510) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 11745222795) (lf 86867056287774) (lf 90169349013516) (lf 11745222795)) (node (lf 105015642742935) (lf 1080958479172468766) (lf 105015642742935) (lf 105015642742935)) (node (lf 1108007568553853078) (lf 963869282075787316) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1135043461982748852) (lf 85221546786828) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 153933104447496) (lf 1116988376039227438) (lf 129752305074196) (lf 153933104447496)) (node (lf 4228309039) (lf 963857187447930910) (lf 4228309039) (lf 4228309039)) (node (lf 8523603999) (lf 9371954895824997842998) (lf 8523603999) (lf 8523603999)) (node (lf 1139548161054703804) (lf 16845537300) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 12416508041) (lf 1144021520621748288) (lf 15838576688) (lf 12416508041)) (node (lf 1035945575395639430) (lf 918828887621337132) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577798375) (lf 963880277192114248) (lf 16577798375) (lf 16577798375)) (node (lf 3391789) (lf 135252279517302) (lf 3391789) (lf 3391789)))) (node (node (node (lf 4764852231) (lf 3482023) (lf 7305586267904576503816) (lf 4764852231)) (node (lf 12282388627) (lf 138546787287107) (lf 12282388627) (lf 12282388627)) (node (lf 44535523156041) (lf 1008901980485746734) (lf 44535523156041) (lf 44535523156041)) (node (lf 1144046262788374758) (lf 1080987070233313366) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 1712265) (lf 1144003926154002462) (lf 8781325797102559870990) (lf 1712265)) (node (lf 136902151184565) (lf 7527082316872943042590) (lf 136902151184565) (lf 136902151184565)) (node (lf 794697) (lf 1080987067951611956) (lf 794697) (lf 794697)) (node (lf 140204444672215) (lf 1130538755796418572) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 14966579351) (lf 963877534721294388) (lf 107762206408726) (lf 14966579351)) (node (lf 9371810785588483047582) (lf 1135039058096914462) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 106994141370981130044981282) (lf 918839882737614912) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3162371) (lf 10403102742) (lf 3162371) (lf 3162371))) (node (node (lf 11611234443) (lf 1117002666804314179) (lf 7674737355146901635140) (lf 11611234443)) (node (lf 4899512329) (lf 1116987273641623596) (lf 4899512329) (lf 4899512329)) (node (lf 1621361843598295112) (lf 1135039060915486792) (lf 1621361843598295112) (lf 1621361843598295112)) (node (lf 3359031) (lf 16845930564) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1106053) (lf 3342661) (lf 1130538760359821392) (lf 1106053)) (node (lf 130303739076749) (lf 131955087138892) (lf 127556637229126) (lf 130303739076749)) (node (lf 1044949476249731208) (lf 8264952088618760306734) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16040943787) (lf 9298167931624653324364) (lf 16040943787) (lf 16040943787))) (node (node (lf 1006739467) (lf 3408255) (lf 7305793433487435923464) (lf 1006739467)) (node (lf 134702859493557) (lf 1117015863829921888) (lf 134702859493557) (lf 134702859493557)) (node (lf 16309215443) (lf 7379517383576880857140) (lf 16309215443) (lf 16309215443)) (node (lf 7986896979) (lf 90170356359204) (lf 7986896979) (lf 7986896979))) (node (node (lf 98966046916740) (lf 1008913530458210348) (lf 130851414065166) (lf 98966046916740)) (node (lf 2056371) (lf 8265006123018195828766) (lf 2056371) (lf 2056371)) (node (lf 2056395) (lf 1080973873946099766) (lf 2056395) (lf 2056395)) (node (lf 8121147497) (lf 1098963530759962638) (lf 8121147497) (lf 8121147497))) (node (node (lf 10773348927598900822020) (lf 131953610481718) (lf 11140464678) (lf 10773348927598900822020)) (node (lf 46734412161093) (lf 9150395803058917769260) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852630117) (lf 8265105220901695832128) (lf 7852630117) (lf 7852630117)) (node (lf 3162383) (lf 101166211096614) (lf 3162383) (lf 3162383)))) (node (node (node (lf 872488965) (lf 3342675) (lf 1099009161364930670) (lf 872488965)) (node (lf 61026049777679) (lf 123151745400899) (lf 61026049777679) (lf 61026049777679)) (node (lf 100344827939109294114947084) (lf 8265006131814288850990) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132507057823949) (lf 1117010363385823310) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 13758472325) (lf 878301993499017246) (lf 127552476479496) (lf 13758472325)) (node (lf 65424633159703) (lf 1135043458626453624) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426780905495) (lf 900818887158333492) (lf 65426780905495) (lf 65426780905495)) (node (lf 139104933028083) (lf 1098963530357309448) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 118209782210711) (lf 918841538044854318) (lf 7305793440084505690132) (lf 118209782210711)) (node (lf 12953559221) (lf 8265060166213724373022) (lf 12953559221) (lf 12953559221)) (node (lf 16980353229) (lf 131953609834550) (lf 16980353229) (lf 16980353229)) (node (lf 2072827) (lf 891797948303196180) (lf 2072827) (lf 2072827))) (node (node (lf 10847144912192639614982) (lf 963875879145463872) (lf 134152767569968) (lf 10847144912192639614982)) (node (lf 47834058006599) (lf 9150449846254446313516) (lf 47834058006599) (lf 47834058006599)) (node (lf 1892455) (lf 918844280784126024) (lf 1892455) (lf 1892455)) (node (lf 3178789) (lf 129752774836272) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13221601413) (lf 3260771) (lf 8559928836122088685576) (lf 13221601413)) (node (lf 35737416622125) (lf 117660831105108) (lf 35737416622125) (lf 35737416622125)) (node (lf 8707854107422429315212) (lf 1080976072432517166) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 69826438324303) (lf 1135024762163740756) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 96217938911371) (lf 1008895937332641822) (lf 1062950676525318156) (lf 96217938911371)) (node (lf 9076653869361651925158) (lf 7379481342685233922078) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 712789) (lf 1135006070466002996) (lf 712789) (lf 712789)) (node (lf 69827109511223) (lf 891797947766325260) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 156134677839884) (lf 1144021519413788718) (lf 828752501456273430) (lf 156134677839884)) (node (lf 8523341871) (lf 1134993975838146590) (lf 8523341871) (lf 8523341871)) (node (lf 17114587351) (lf 9372062982216054931510) (lf 17114587351) (lf 17114587351)) (node (lf 2089087) (lf 138001058545686) (lf 2089087) (lf 2089087))) (node (node (lf 15637880997) (lf 109962102161480) (lf 936856486981271620) (lf 15637880997)) (node (lf 57729259987013) (lf 9298077842039919706156) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040911047) (lf 1135017065582329928) (lf 16040911047) (lf 16040911047)) (node (lf 3506479) (lf 1130512371275055172) (lf 3506479) (lf 3506479)))) (node (node (node (lf 11208302727) (lf 3309941) (lf 7231871349203642138632) (lf 11208302727)) (node (lf 1482805) (lf 139646433132611) (lf 1482805) (lf 1482805)) (node (lf 12396644407632502292552) (lf 1144009971320127534) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 1144046262788341934) (lf 1117024663345496150) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 12013707411) (lf 783720904101576748) (lf 91268994875406) (lf 12013707411)) (node (lf 516157) (lf 1080962877219045406) (lf 516157) (lf 516157)) (node (lf 761931) (lf 1117024661063794740) (lf 761931) (lf 761931)) (node (lf 136905775308983) (lf 698140415144149006) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1843359) (lf 131953476263988) (lf 127553416003606) (lf 1843359)) (node (lf 175926223028284) (lf 9372080983420424912926) (lf 175926223028284) (lf 175926223028284)) (node (lf 1876163) (lf 9150503900445091135552) (lf 1876163) (lf 1876163)) (node (lf 3227907) (lf 90170355744804) (lf 3227907) (lf 3227907))) (node (node (lf 15771984011) (lf 1135017070347386952) (lf 108864805060676) (lf 15771984011)) (node (lf 57729796874249) (lf 9150548925446248644652) (lf 57729796874249) (lf 57729796874249)) (node (lf 136905372803301) (lf 112155823816780) (lf 136905372803301) (lf 136905372803301)) (node (lf 3359035) (lf 1062958374113345606) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1597573) (lf 3342663) (lf 1130533264412213352) (lf 1597573)) (node (lf 1062952877763674252) (lf 1135019267223158860) (lf 129756331606096) (lf 1062952877763674252)) (node (lf 15772262603) (lf 7379517380278345973806) (lf 15772262603) (lf 15772262603)) (node (lf 68726792478765) (lf 1144046260438679628) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 11476787339) (lf 3539327) (lf 9002893888271801679880) (lf 11476787339)) (node (lf 103915996881045) (lf 1135030259721961539) (lf 103915996881045) (lf 103915996881045)) (node (lf 6241820741) (lf 1080963978207084596) (lf 6241820741) (lf 6241820741)) (node (lf 16577880275) (lf 698139315229851656) (lf 16577880275) (lf 16577880275))) (node (node (lf 2080563219) (lf 1135001675037114412) (lf 7305586274501646270484) (lf 2080563219)) (node (lf 9224227824150015983770) (lf 9371810767442782191646) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6510321749) (lf 8265060179407863906358) (lf 6510321749) (lf 6510321749)) (node (lf 136905775456441) (lf 16845488142) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12148056197) (lf 1144014371850010678) (lf 12349390886) (lf 12148056197)) (node (lf 97926681115941660810297348) (lf 819749695416352812) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852564517) (lf 9371909865326282195008) (lf 7852564517) (lf 7852564517)) (node (lf 3375389) (lf 1044926383417786406) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1409392645) (lf 3391835) (lf 15973179502) (lf 1409392645)) (node (lf 91277957943849737030778894) (lf 136347495546915) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 112713566560397) (lf 9371810776238875213870) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507057627309) (lf 1117015860944044110) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1171471) (lf 900809546275553310) (lf 5534689831825006821388) (lf 1171471)) (node (lf 11437512780695877238806) (lf 1144052856904466556) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 135804653068487) (lf 9298059832039456702516) (lf 135804653068487) (lf 135804653068487)) (node (lf 139104933028021) (lf 1130481581190922252) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 963870386419851410) (lf 95668451049518) (lf 8781532965983954173972) (lf 963870386419851410)) (node (lf 16980091061) (lf 9371864810638310735902) (lf 16980091061) (lf 16980091061)) (node (lf 6510338127) (lf 8265105215404137693238) (lf 6510338127) (lf 6510338127)) (node (lf 2072701) (lf 1130531059751780372) (lf 2072701) (lf 2072701))) (node (node (lf 12282290311) (lf 1008913531800387648) (lf 936856480001851440) (lf 12282290311)) (node (lf 98531217821732469624815622) (lf 900814489111822380) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047274535) (lf 9371864833728054919240) (lf 7047274535) (lf 7047274535)) (node (lf 3326245) (lf 2056240) (lf 3326245) (lf 3326245)))) (node (node (node (lf 7231862348606289805445) (lf 3228009) (lf 7231790284410349322248) (lf 7231862348606289805445)) (node (lf 167130062790700) (lf 16107462740) (lf 167130062790700) (lf 167130062790700)) (node (lf 61028331806735) (lf 95663149400110) (lf 61028331806735) (lf 61028331806735)) (node (lf 69826438094895) (lf 1135030259721961556) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1171597) (lf 131951999082526) (lf 7674737324360576057356) (lf 1171597)) (node (lf 9076653868811560468630) (lf 7895990176750040891422) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 712777) (lf 131953475616820) (lf 712777) (lf 712777)) (node (lf 69826975162455) (lf 1044920335097200652) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 1279072875734794252) (lf 900818886352986164) (lf 8781397859094644441110) (lf 1279072875734794252)) (node (lf 12953575583) (lf 9150548917749667250206) (lf 12953575583) (lf 12953575583)) (node (lf 6510338129) (lf 900825484228100160) (lf 6510338129) (lf 6510338129)) (node (lf 14093884496544365527102) (lf 1130512368188047382) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 127555698213028) (lf 109962102210632) (lf 1044943977549987910) (lf 127555698213028)) (node (lf 44535120453641) (lf 1008900880974069804) (lf 44535120453641) (lf 44535120453641)) (node (lf 15503777959) (lf 9150548940839411433544) (lf 15503777959) (lf 15503777959)) (node (lf 3309873) (lf 1062957274601717828) (lf 3309873) (lf 3309873)))) (node (node (node (lf 13355835527) (lf 3449251) (lf 101164196954120) (lf 13355835527)) (node (lf 11363464594523139899412) (lf 131955757965398) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 123709085556937) (lf 9298122879135705120814) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507192074449) (lf 9372062999808240975958) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 7748434236364146507923) (lf 864785697394393132) (lf 1107986672933322766) (lf 7748434236364146507923)) (node (lf 11585104751533025017898) (lf 7379517371482252951582) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 1827037) (lf 7379562420672666271798) (lf 1827037) (lf 1827037)) (node (lf 140204310323415) (lf 101165472792590) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1335331) (lf 1144021519816441908) (lf 135249997512726) (lf 1335331)) (node (lf 12953575609) (lf 783720898397323308) (lf 12953575609) (lf 12953575609)) (node (lf 1892547) (lf 963875879145553984) (lf 1892547) (lf 1892547)) (node (lf 3350935) (lf 882795697320525860) (lf 3350935) (lf 3350935))) (node (node (lf 24741897609229) (lf 112161125417036) (lf 9002947964452679057476) (lf 24741897609229)) (node (lf 110514274869385) (lf 9150593961442522431532) (lf 110514274869385) (lf 110514274869385)) (node (lf 16712016101) (lf 1117004865827618892) (lf 16712016101) (lf 16712016101)) (node (lf 3522875) (lf 1130537660177088582) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1597575) (lf 3359055) (lf 15570526312) (lf 1597575)) (node (lf 26941189349415) (lf 1144026468625399884) (lf 26941189349415) (lf 26941189349415)) (node (lf 1679437) (lf 8264961095818015064110) (lf 1679437) (lf 1679437)) (node (lf 13429720636300764741676) (lf 117653516222542) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 5167489035) (lf 774708756708950046) (lf 8560181037701221892104) (lf 5167489035)) (node (lf 9002857885867424759972) (lf 1144037463741677664) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 64327135043605) (lf 864790090139303988) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727597867123) (lf 101165472743432) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 5838921751) (lf 819750800632234030) (lf 82473304375316) (lf 5838921751)) (node (lf 532541) (lf 7896107270340352737310) (lf 532541) (lf 532541)) (node (lf 6241820749) (lf 963870381587415094) (lf 6241820749) (lf 6241820749)) (node (lf 136905708437688) (lf 738671711003901972) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 125906229502117) (lf 900827140743299136) (lf 8781587019075087368230) (lf 125906229502117)) (node (lf 125907571875973) (lf 1080963977670213676) (lf 125907571875973) (lf 125907571875973)) (node (lf 15638241477) (lf 9371954901322555981888) (lf 15638241477) (lf 15638241477)) (node (lf 3490077) (lf 1107976778201088038) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4630683653) (lf 3539291) (lf 16375832692) (lf 4630683653)) (node (lf 105015105872015) (lf 138549404860494) (lf 105015105872015) (lf 105015105872015)) (node (lf 130306155323533) (lf 8265042160611307880494) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104127393965) (lf 138554572243022) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 43433863667727) (lf 918841536971112478) (lf 8707529812508821061644) (lf 43433863667727)) (node (lf 135802102669463) (lf 774706002561171486) (lf 135802102669463) (lf 135802102669463)) (node (lf 1108007568553951430) (lf 8265060178308352278580) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9298276040563618513076) (lf 1130485979237498892) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1543675913) (lf 1008901980485607470) (lf 108861583835156) (lf 1543675913)) (node (lf 4362592311) (lf 131951999172638) (lf 4362592311) (lf 4362592311)) (node (lf 8523604055) (lf 9371909859828724056118) (lf 8523604055) (lf 8523604055)) (node (lf 14020088513050138345532) (lf 1130534358286712852) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 8486322024707295297670) (lf 1135012670153392192) (lf 1044943972181000240) (lf 8486322024707295297670)) (node (lf 1035945575462789314) (lf 9150485875051465343020) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7986798663) (lf 131954817744968) (lf 7986798663) (lf 7986798663)) (node (lf 3309863) (lf 127555698122856) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2617319431) (lf 3244397) (lf 8781316786604770230280) (lf 2617319431)) (node (lf 92487031301390908245950482) (lf 136350381572180) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 100948774286038799349235726) (lf 1116988373153202222) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 132507192058031) (lf 139654083887188) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1712271) (lf 1116999920575774750) (lf 828743704826249230) (lf 1712271)) (node (lf 12953526455) (lf 9297942726354516951070) (lf 12953526455) (lf 12953526455)) (node (lf 794709) (lf 8265105214304626065460) (lf 794709) (lf 794709)) (node (lf 140204444672243) (lf 1130534357749841932) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 1288081174635470862) (lf 98966985932852) (lf 10066722838) (lf 1288081174635470862)) (node (lf 17114325175) (lf 9150593953745941037086) (lf 17114325175) (lf 17114325175)) (node (lf 123709958095056) (lf 9150485886046581620800) (lf 123709958095056) (lf 123709958095056)) (node (lf 1148555360443678910) (lf 1130534358420930582) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 1400875) (lf 1008916280780783688) (lf 15570763880) (lf 1400875)) (node (lf 5436416069) (lf 1144008871808450604) (lf 5436416069) (lf 5436416069)) (node (lf 1621361843598311524) (lf 9150593976835685220424) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3391797) (lf 1130537660042870852) (lf 3391797) (lf 3391797)))) (node (node (node (lf 7305658333200028598407) (lf 3391869) (lf 1044909887320358920) (lf 7305658333200028598407)) (node (lf 101716973740197) (lf 1117010368419266646) (lf 101716973740197) (lf 101716973740197)) (node (lf 15101206733) (lf 9371954891426951331886) (lf 15101206733) (lf 15101206733)) (node (lf 1085498367919587536) (lf 1144046261780856928) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 172037) (lf 918841537910636588) (lf 8560172033800502018062) (lf 172037)) (node (lf 1548443) (lf 8264961087021922041886) (lf 1548443) (lf 1548443)) (node (lf 1810587) (lf 1080969475899523126) (lf 1810587) (lf 1810587)) (node (lf 9372063017957968363702) (lf 1130512367651176462) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 417827) (lf 900827140072210486) (lf 11006246948) (lf 417827)) (node (lf 581699) (lf 9297942734051098345516) (lf 581699) (lf 581699)) (node (lf 1925283) (lf 1135012667535769664) (lf 1925283) (lf 1925283)) (node (lf 3178761) (lf 1062939682415673380) (lf 3178761) (lf 3178761))) (node (node (lf 59926672416781) (lf 112163272949836) (lf 127556503011396) (lf 59926672416781)) (node (lf 128107132035269) (lf 1135039059036438572) (lf 128107132035269) (lf 128107132035269)) (node (lf 16175145161) (lf 1008918473160163404) (lf 16175145161) (lf 16175145161)) (node (lf 3440961) (lf 16845946950) (lf 3440961) (lf 3440961)))))) (node (node (node (node (node (lf 90119) (lf 3195205) (lf 1130534362313244752) (lf 90119)) (node (lf 130303739125925) (lf 1008918479804039244) (lf 8707800060372300988486) (lf 130303739125925)) (node (lf 8560226109437932765320) (lf 7527082325669036064814) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906726091) (lf 1080981572004003916) (lf 15906726091) (lf 15906726091))) (node (node (lf 13490004101) (lf 3539325) (lf 1044936277747367944) (lf 13490004101)) (node (lf 134702322573461) (lf 131956429054048) (lf 134702322573461) (lf 134702322573461)) (node (lf 16175079633) (lf 9372062977818008420398) (lf 16175079633) (lf 16175079633)) (node (lf 7986913395) (lf 1144050660901109880) (lf 7986913395) (lf 7986913395))) (node (node (lf 98966046916740) (lf 1008900880973791267) (lf 8781587005880947834894) (lf 98966046916740)) (node (lf 2056383) (lf 864777995108745246) (lf 2056383) (lf 2056383)) (node (lf 1728715) (lf 900819986669961270) (lf 1728715) (lf 1728715)) (node (lf 2039929) (lf 1130533258372415502) (lf 2039929) (lf 2039929))) (node (node (lf 1351717) (lf 1008906383028650038) (lf 129753378816036) (lf 1351717)) (node (lf 1663171) (lf 7896017206044386557996) (lf 1663171) (lf 1663171)) (node (lf 7852597349) (lf 1116998268757901376) (lf 7852597349) (lf 7852597349)) (node (lf 3195149) (lf 11007123492) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1597587) (lf 3244369) (lf 1130537662727225452) (lf 1597587)) (node (lf 25841409253391) (lf 117658683621454) (lf 25841409253391) (lf 25841409253391)) (node (lf 59928551661581) (lf 7527136368864564609070) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127639725) (lf 139646433132622) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 11610988683) (lf 878300893987373086) (lf 9002947931467330224136) (lf 11610988683)) (node (lf 1499191) (lf 139654084190334) (lf 1499191) (lf 1499191)) (node (lf 7986667543) (lf 9298023803242437673012) (lf 7986667543) (lf 7986667543)) (node (lf 68727329169461) (lf 1044920334828765192) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 118209782145171) (lf 900815587818102830) (lf 101165002260500) (lf 118209782145171)) (node (lf 499757) (lf 9371846796239801221150) (lf 499757) (lf 499757)) (node (lf 1024093) (lf 1144014369366589494) (lf 1024093) (lf 1024093)) (node (lf 1040507) (lf 101165002874900) (lf 1040507) (lf 1040507))) (node (node (lf 56628540203047) (lf 105564055699520) (lf 114361557975088) (lf 56628540203047)) (node (lf 1026930679425286276) (lf 7896071249239915102252) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16443547845) (lf 9372062987713613070400) (lf 16443547845) (lf 16443547845)) (node (lf 3473695) (lf 114359611818032) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13221568645) (lf 3514795) (lf 5534653800828964536328) (lf 13221568645)) (node (lf 1071952929991475342) (lf 117653516222499) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 8117504253868195217548) (lf 918829986730311726) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9298226494919463764140) (lf 1008923970718318676) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10671480967) (lf 107212987596830) (lf 828753600296828940) (lf 10671480967)) (node (lf 135802505322663) (lf 9150359766565317345310) (lf 135802505322663) (lf 135802505322663)) (node (lf 9076798001593970114710) (lf 1008905279020580916) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023543) (lf 137998104920076) (lf 2023543) (lf 2023543))) (node (node (lf 1302683) (lf 1135002774548742190) (lf 130851816718356) (lf 1302683)) (node (lf 4228309023) (lf 1008893184392724510) (lf 4228309023) (lf 4228309023)) (node (lf 15101321431) (lf 1117024661198012470) (lf 15101321431) (lf 15101321431)) (node (lf 1139548161054572732) (lf 738675561106538518) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 15637880999) (lf 918844280247222307) (lf 15972810800) (lf 15637880999)) (node (lf 1646665) (lf 8265060173910305767468) (lf 1646665) (lf 1646665)) (node (lf 15638257863) (lf 1008916274136907848) (lf 15638257863) (lf 15638257863)) (node (lf 3457325) (lf 1507483) (lf 3457325) (lf 3457325)))) (node (node (node (lf 2617434119) (lf 3178869) (lf 7674521149379438624776) (lf 2617434119)) (node (lf 16308953267) (lf 138551552344148) (lf 16308953267) (lf 16308953267)) (node (lf 53331750412365) (lf 131953072963630) (lf 53331750412365) (lf 53331750412365)) (node (lf 9372026984762366017710) (lf 9150593984532266614870) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 114358739894408) (lf 1144001175226966046) (lf 82472901722126) (lf 114358739894408)) (node (lf 16711622837) (lf 810734799982854174) (lf 16711622837) (lf 16711622837)) (node (lf 991329) (lf 9150593965840568942644) (lf 991329) (lf 991329)) (node (lf 140204444672183) (lf 10403020812) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 12819095695) (lf 1008905283517022260) (lf 108861718052886) (lf 12819095695)) (node (lf 1581121) (lf 1144046257351671838) (lf 1581121) (lf 1581121)) (node (lf 1892581) (lf 7896125303430559924288) (lf 1892581) (lf 1892581)) (node (lf 3187075) (lf 10067337238) (lf 3187075) (lf 3187075))) (node (node (lf 15772000427) (lf 1117002671837872200) (lf 8560181070686570725444) (lf 15772000427)) (node (lf 57729259970569) (lf 1144008871808499756) (lf 57729259970569) (lf 57729259970569)) (node (lf 136905372803303) (lf 1144046260170244168) (lf 136905372803303) (lf 136905372803303)) (node (lf 3408183) (lf 936857584546742342) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1138821) (lf 3162439) (lf 13959913552) (lf 1138821)) (node (lf 846771849111306380) (lf 1117004868713644108) (lf 129755660517446) (lf 846771849111306380)) (node (lf 5302231115) (lf 1080962878292787246) (lf 5302231115) (lf 5302231115)) (node (lf 9224444023324234301610) (lf 9371954907919625748556) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9597722763) (lf 3441023) (lf 7674728314962298044424) (lf 9597722763)) (node (lf 101716973625493) (lf 1117015860944044099) (lf 101716973625493) (lf 101716973625493)) (node (lf 14430134419) (lf 7527091336166825705524) (lf 14430134419) (lf 14430134419)) (node (lf 7986896947) (lf 107762542403652) (lf 7986896947) (lf 7986896947))) (node (node (lf 98966046916740) (lf 131952939393068) (lf 6124994653782087483412) (lf 98966046916740)) (node (lf 1400987) (lf 1080969474288910366) (lf 1400987) (lf 1400987)) (node (lf 1663131) (lf 9371846809433940754486) (lf 1663131) (lf 1663131)) (node (lf 8121131113) (lf 1107970730014720014) (lf 8121131113) (lf 8121131113))) (node (node (lf 12148121765) (lf 1116992774085738550) (lf 882806693175001126) (lf 12148121765)) (node (lf 97926681115943860034904130) (lf 9297969755648862617644) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7315693637) (lf 1080981571198697536) (lf 7315693637) (lf 7315693637)) (node (lf 3244303) (lf 882796796832153638) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1409359877) (lf 3539285) (lf 1130537662861443182) (lf 1409359877)) (node (lf 91276186993368266130636814) (lf 123158389325902) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 100344827939107644646129676) (lf 1080969475362652206) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 132507057823917) (lf 1135024762163740750) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 13758734477) (lf 864780749256523806) (lf 129751499767816) (lf 13758734477)) (node (lf 11437260579116744491030) (lf 1144050655733727352) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 103367511432038389123694614) (lf 7896107282434980642868) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 136905641320629) (lf 10402988040) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 118209782145159) (lf 95668451000366) (lf 7674728321559367811092) (lf 118209782145159)) (node (lf 12953559213) (lf 1080976071358775326) (lf 12953559213) (lf 12953559213)) (node (lf 138553499295948) (lf 1116992771199762486) (lf 138553499295948) (lf 138553499295948)) (node (lf 2089211) (lf 1130512368053829652) (lf 2089211) (lf 2089211))) (node (node (lf 12282355879) (lf 963877535526600768) (lf 135252279214128) (lf 12282355879)) (node (lf 98531217821735768226848834) (lf 9298023798844391161900) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7449944167) (lf 8265060189303468556360) (lf 7449944167) (lf 7449944167)) (node (lf 3195173) (lf 138004547862576) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11074183301) (lf 3309923) (lf 78074452492296) (lf 11074183301)) (node (lf 1369129474381430828) (lf 123156241842260) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 8707854109071898083468) (lf 9150503890549486485550) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 69826438324271) (lf 1144031961552699476) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 96217938911367) (lf 1008893184392585246) (lf 12349177868) (lf 96217938911367)) (node (lf 9076653869361651925142) (lf 7527055295275178770462) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510272585) (lf 1144013269854961716) (lf 6510272585) (lf 6510272585)) (node (lf 66528440148023) (lf 1130512367516958732) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 156136825323532) (lf 819754099167117364) (lf 90170020102166) (lf 156136825323532)) (node (lf 8523341855) (lf 1144001175227105310) (lf 8523341855) (lf 8523341855)) (node (lf 14967038111) (lf 9372080996614564446262) (lf 14967038111) (lf 14967038111)) (node (lf 14093884496544902529118) (lf 882790749182656534) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 15637717129) (lf 109956397858883) (lf 1044942878038360132) (lf 15637717129)) (node (lf 40136939708425) (lf 9371864818334892130348) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911015) (lf 1144024264971288648) (lf 16040911015) (lf 16040911015)) (node (lf 3178801) (lf 936856485035114564) (lf 3178801) (lf 3178801)))) (node (node (node (lf 13355786375) (lf 3252619) (lf 7305658325498614562824) (lf 13355786375)) (node (lf 29140480991253) (lf 139651063988308) (lf 29140480991253) (lf 29140480991253)) (node (lf 1513254010252525640) (lf 8265105211006091182126) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 1144045712696983726) (lf 1135039061855010902) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 14161191059) (lf 878297596391964716) (lf 101164599607310) (lf 14161191059)) (node (lf 499763) (lf 9150395795362336374814) (lf 499763) (lf 499763)) (node (lf 1007709) (lf 1135039059573309492) (lf 1007709) (lf 1007709)) (node (lf 140204310421719) (lf 738675560569667598) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 15101075615) (lf 1116991674574110772) (lf 129752439291926) (lf 15101075615)) (node (lf 1441187619047702576) (lf 6715398563727063498796) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1876131) (lf 9298077853035035983936) (lf 1876131) (lf 1876131)) (node (lf 3293443) (lf 137999715532836) (lf 3293443) (lf 3293443))) (node (node (lf 8633859947400709554314) (lf 1144024267454660680) (lf 8560226106682844512324) (lf 8633859947400709554314)) (node (lf 7047028745) (lf 9298122878036193493036) (lf 7047028745) (lf 7047028745)) (node (lf 132506789388489) (lf 963882476215320652) (lf 132506789388489) (lf 132506789388489)) (node (lf 3391803) (lf 1130533262130511942) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1138823) (lf 3457357) (lf 1071984265065775208) (lf 1138823)) (node (lf 8707709974640019669132) (lf 1135019264605519939) (lf 130855843250256) (lf 8707709974640019669132)) (node (lf 13758980235) (lf 7527091332868290822190) (lf 13758980235) (lf 13758980235)) (node (lf 68726792429645) (lf 9298276018015710412876) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 7453250302387237781643) (lf 89620801413150) (lf 9076680864566774104072) (lf 7453250302387237781643)) (node (lf 134702859460773) (lf 1135030264486920288) (lf 134702859460773) (lf 134702859460773)) (node (lf 7852433477) (lf 9150404814656219037748) (lf 7852433477) (lf 7852433477)) (node (lf 16577880243) (lf 738675560167014408) (lf 16577880243) (lf 16577880243))) (node (node (lf 2080563207) (lf 1144008874291871788) (lf 7674521155976508391444) (lf 2080563207)) (node (lf 1548349) (lf 7527172388865490616350) (lf 1548349) (lf 1548349)) (node (lf 6510321741) (lf 9298077847537477845046) (lf 6510321741) (lf 6510321741)) (node (lf 136905641238713) (lf 698140415546802196) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 15369412773) (lf 1144021519950659638) (lf 7674728331454972461094) (lf 15369412773)) (node (lf 97926681115943859833552900) (lf 819749695819005996) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 6778560549) (lf 1080987068756918336) (lf 6778560549) (lf 6778560549)) (node (lf 3391773) (lf 1062940781927301158) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2483134469) (lf 3440987) (lf 16846274670) (lf 2483134469)) (node (lf 96218744414351) (lf 136350381572174) (lf 96218744414351) (lf 96218744414351)) (node (lf 130305886871693) (lf 7527172397661583638574) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104127590605) (lf 1135030259721961550) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 25840603750411) (lf 900806791725080606) (lf 6051198665889813790732) (lf 25840603750411)) (node (lf 11437512784544503480342) (lf 6420241643651337650206) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 122609976533143) (lf 9371846808334429126708) (lf 122609976533143) (lf 122609976533143)) (node (lf 136905641205941) (lf 698139315498287116) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 963870385950048390) (lf 95663149309998) (lf 107762072190996) (lf 963870385950048390)) (node (lf 16980091053) (lf 86867056377886) (lf 16980091053) (lf 16980091053)) (node (lf 8523620447) (lf 1080981570527608886) (lf 8523620447) (lf 8523620447)) (node (lf 14020088513050675347548) (lf 1062934734143586324) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 15503646887) (lf 131954281570368) (lf 1044942872669356080) (lf 15503646887)) (node (lf 127008023060679) (lf 7896107278036934131756) (lf 127008023060679) (lf 127008023060679)) (node (lf 7986864231) (lf 109956800561224) (lf 7986864231) (lf 7986864231)) (node (lf 3162407) (lf 107764488822852) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1105927) (lf 3309929) (lf 7305577260705321746440) (lf 1105927)) (node (lf 1466419) (lf 16106815555) (lf 1466419) (lf 1466419)) (node (lf 61028197556239) (lf 963865983540903982) (lf 61028197556239) (lf 61028197556239)) (node (lf 140203907735787) (lf 1144037459110920276) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 14026924173) (lf 131954482855966) (lf 8560226075896518934540) (lf 14026924173)) (node (lf 106115288719541) (lf 8264925058224903012382) (lf 106115288719541) (lf 106115288719541)) (node (lf 991319) (lf 1116991671688134708) (lf 991319) (lf 991319)) (node (lf 69826975162423) (lf 1062934733606715404) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 1302559) (lf 900827139937992756) (lf 91269531746326) (lf 1302559)) (node (lf 17114341567) (lf 9298122870339612098590) (lf 17114341567) (lf 17114341567)) (node (lf 1585320401457348688) (lf 7896107289032050409536) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 115457101795695841518534718) (lf 936833944711200790) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 127554490237064) (lf 109956800512067) (lf 13289062470) (lf 127554490237064)) (node (lf 7047028807) (lf 131952938696748) (lf 7047028807) (lf 7047028807)) (node (lf 9076870068535266164902) (lf 9298122893429356281928) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3277107) (lf 1071964473856475204) (lf 3277107) (lf 3277107)))) (node (node (node (lf 11208417415) (lf 3187075) (lf 882780298319101960) (lf 11208417415)) (node (lf 11363716799950764785700) (lf 131955757334595) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 132505178579145) (lf 1080987067548958766) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507057856721) (lf 9372081014206750490710) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1220629) (lf 900814494413422636) (lf 12349194254) (lf 1220629)) (node (lf 1564861) (lf 819741998834958366) (lf 1564861) (lf 1564861)) (node (lf 1810643) (lf 864791189650931766) (lf 1810643) (lf 1810643)) (node (lf 140204310323383) (lf 882790748645785614) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 303139) (lf 864791194952532022) (lf 747687701318516772) (lf 303139)) (node (lf 12953559225) (lf 7895990184446622285868) (lf 12953559225) (lf 12953559225)) (node (lf 1892515) (lf 1008911876090347584) (lf 1892515) (lf 1892515)) (node (lf 3482023) (lf 891802896575283236) (lf 3482023) (lf 3482023))) (node (node (lf 59926403964941) (lf 112163272900684) (lf 114362363281476) (lf 59926403964941)) (node (lf 128107132035271) (lf 9298167914032467279916) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638241481) (lf 1135019264605536332) (lf 15638241481) (lf 15638241481)) (node (lf 3350935) (lf 1107994370387132486) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204363) (lf 3408207) (lf 16846225512) (lf 1204363)) (node (lf 26941189349391) (lf 10939433038) (lf 26941189349391) (lf 26941189349391)) (node (lf 42336231399437) (lf 1080963977804431406) (lf 42336231399437) (lf 42336231399437)) (node (lf 139104396091627) (lf 123151745450062) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 3020005381) (lf 878296495940796446) (lf 8707754990291166740488) (lf 3020005381)) (node (lf 9002857885867424759956) (lf 136355549307000) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 102762974726246480931749908) (lf 7896071253637961613364) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 68727597867093) (lf 882790748243132424) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 30238650327059) (lf 864786790262095907) (lf 8707601874500905631764) (lf 30238650327059)) (node (lf 8389140541) (lf 8265042151815214858270) (lf 8389140541) (lf 8389140541)) (node (lf 8389369941) (lf 1008906378532208694) (lf 8389369941) (lf 8389369941)) (node (lf 1121531563521933496) (lf 747682760227078164) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 125905692565637) (lf 918841539252813888) (lf 114360350015526) (lf 125905692565637)) (node (lf 125907840311429) (lf 9150404810258172526636) (lf 125907840311429) (lf 125907840311429)) (node (lf 15638241445) (lf 1117024661869101120) (lf 15638241445) (lf 15638241445)) (node (lf 3522845) (lf 11141341222) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4630814725) (lf 3318163) (lf 16846323828) (lf 4630814725)) (node (lf 131404458746023) (lf 138546787237955) (lf 131404458746023) (lf 131404458746023)) (node (lf 130306960629957) (lf 1080973873409228846) (lf 130306960629957) (lf 130306960629957)) (node (lf 9298240007368016167116) (lf 139654083887182) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 9961448981879698046982) (lf 89620801503262) (lf 828744804203675660) (lf 9961448981879698046982)) (node (lf 100617327796375) (lf 774706002963824670) (lf 100617327796375) (lf 100617327796375)) (node (lf 999917328870719638) (lf 9298077846437966217268) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1135043461982863540) (lf 738675560435449868) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 188437) (lf 1008913530592428078) (lf 8560226080294565445652) (lf 188437)) (node (lf 4362592303) (lf 1116979577060179998) (lf 4362592303) (lf 4362592303)) (node (lf 6376054815) (lf 1080987068085829686) (lf 6376054815) (lf 6376054815)) (node (lf 114852565098911132447113276) (lf 1098963531162615828) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 12416508069) (lf 1135012667535679552) (lf 1044949469739221040) (lf 12416508069)) (node (lf 963880284776317062) (lf 9298059827641410191404) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7986798631) (lf 1117002666804363336) (lf 7986798631) (lf 7986798631)) (node (lf 3326247) (lf 129754721378412) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4764803079) (lf 3309933) (lf 81372987424776) (lf 4764803079)) (node (lf 12282405043) (lf 136347495596099) (lf 12282405043) (lf 12282405043)) (node (lf 100949364644900102929465358) (lf 1135002771931119662) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 140203907735727) (lf 1135043453861691476) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1155209) (lf 1134996726899245086) (lf 81373390077966) (lf 1155209)) (node (lf 136902151184567) (lf 9371729702649489375262) (lf 136902151184567) (lf 136902151184567)) (node (lf 696393) (lf 1080981570393391156) (lf 696393) (lf 696393)) (node (lf 136905775538391) (lf 1098963530625744908) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 10551960982613777367054) (lf 98961684193332) (lf 936849887629803542) (lf 10551960982613777367054)) (node (lf 12819226783) (lf 9298167906335885885470) (lf 12819226783) (lf 12819226783)) (node (lf 843877) (lf 9298059838636526469184) (lf 843877) (lf 843877)) (node (lf 1148555360443547838) (lf 1098963531296833558) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 3154485291) (lf 131954817695811) (lf 15839199340) (lf 3154485291)) (node (lf 57729796874309) (lf 963864884029325356) (lf 57729796874309) (lf 57729796874309)) (node (lf 1621353597059760200) (lf 9298167929425630068808) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3424565) (lf 1107993270875504708) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1122313) (lf 3416479) (lf 9127198728) (lf 1122313)) (node (lf 101716973740181) (lf 1135024764781297750) (lf 101716973740181) (lf 101716973740181)) (node (lf 16174948557) (lf 1117024660661141550) (lf 16174948557) (lf 16174948557)) (node (lf 132507124990160) (lf 9298276029010826690656) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 434197) (lf 94568939372588) (lf 107761669537806) (lf 434197)) (node (lf 2056381) (lf 1080963976730689566) (lf 2056381) (lf 2056381)) (node (lf 1827027) (lf 9150449851752004452406) (lf 1827027) (lf 1827027)) (node (lf 9372063017957968232630) (lf 936833944174329870) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 1351843) (lf 918834390481076278) (lf 1062950678135930916) (lf 1351843)) (node (lf 614467) (lf 9371729710346070769708) (lf 614467) (lf 614467)) (node (lf 1990851) (lf 1144019866924728384) (lf 1990851) (lf 1990851)) (node (lf 3211529) (lf 1130533259848810532) (lf 3211529) (lf 3211529))) (node (node (lf 59926403915789) (lf 963882476215304259) (lf 130855037943876) (lf 59926403915789)) (node (lf 114912455598217) (lf 1144046258291195948) (lf 114912455598217) (lf 114912455598217)) (node (lf 16712016073) (lf 131955086229580) (lf 16712016073) (lf 16712016073)) (node (lf 3506497) (lf 1044949473161969744) (lf 3506497) (lf 3506497)))))) (node (node (node (node (node (lf 548871) (lf 3227973) (lf 1098992668690514000) (lf 548871)) (node (lf 103915460010125) (lf 131955086876748) (lf 114362497499206) (lf 103915460010125)) (node (lf 1044945627757707400) (lf 810743596075876398) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15906726059) (lf 1080987069562224716) (lf 15906726059) (lf 15906726059))) (node (node (lf 13490004101) (lf 3359103) (lf 1071957875511640072) (lf 13490004101)) (node (lf 103916265447589) (lf 131956428505155) (lf 103916265447589) (lf 103916265447589)) (node (lf 5839167571) (lf 9372080992216517935150) (lf 5839167571) (lf 5839167571)) (node (lf 7852679251) (lf 1144052859924365436) (lf 7852679251) (lf 7852679251))) (node (node (lf 10000416900) (lf 1008900885470511148) (lf 114358739402766) (lf 10000416900)) (node (lf 1466539) (lf 864777995511398430) (lf 1466539) (lf 1466539)) (node (lf 2056403) (lf 7896107283534492270646) (lf 2056403) (lf 2056403)) (node (lf 66528440393833) (lf 1071941932995690510) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10773132750418740527108) (lf 1008906378532118582) (lf 101166210220070) (lf 10773132750418740527108)) (node (lf 1728707) (lf 8264952087519248678956) (lf 1728707) (lf 1728707)) (node (lf 7047258181) (lf 1135012667535818816) (lf 7047258181) (lf 7047258181)) (node (lf 3244301) (lf 16845668388) (lf 3244301) (lf 3244301)))) (node (node (node (lf 7158066364012550996100) (lf 3162451) (lf 15838961772) (lf 7158066364012550996100)) (node (lf 61026049810471) (lf 117653516173379) (lf 61026049810471) (lf 61026049810471)) (node (lf 100344827939109294114947140) (lf 864786791604420654) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 130307900154029) (lf 1008923970718318670) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 13758472331) (lf 819744752982736926) (lf 114358336749576) (lf 13758472331)) (node (lf 30239992635415) (lf 139654084452478) (lf 30239992635415) (lf 30239992635415)) (node (lf 65426781003847) (lf 9371810779537410097204) (lf 65426781003847) (lf 65426781003847)) (node (lf 112434676557187077582389332) (lf 1062934733338279944) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 100615985488007) (lf 900827139535339566) (lf 9932505108) (lf 100615985488007)) (node (lf 8389107757) (lf 918821190637289502) (lf 8389107757) (lf 8389107757)) (node (lf 15101305037) (lf 963870381587464246) (lf 15101305037) (lf 15101305037)) (node (lf 1007731) (lf 882790749048438804) (lf 1007731) (lf 1007731))) (node (node (lf 10846928735012479320070) (lf 105558753960000) (lf 129754720993328) (lf 10846928735012479320070)) (node (lf 1026932878448541828) (lf 8265006130714777223212) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16443547813) (lf 9372081002112122585152) (lf 16443547813) (lf 16443547813)) (node (lf 3490079) (lf 138002668585008) (lf 3490079) (lf 3490079)))) (node (node (node (lf 10000375941) (lf 3539297) (lf 76974940848136) (lf 10000375941)) (node (lf 1071961176664260750) (lf 117658683621460) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8707800064226900869260) (lf 918829987132964910) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9298240007367613317292) (lf 131955757334612) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 11745222791) (lf 963859941058854942) (lf 101164465389580) (lf 11745222791)) (node (lf 135801968320663) (lf 9371720695450234617886) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510272597) (lf 131953475567668) (lf 6510272597) (lf 6510272597)) (node (lf 69827109511271) (lf 101165472776204) (lf 69827109511271) (lf 69827109511271))) (node (node (lf 1269907) (lf 1135014320159031342) (lf 134150351650836) (lf 1269907)) (node (lf 8523341879) (lf 131951999221790) (lf 8523341879) (lf 8523341879)) (node (lf 17114603743) (lf 1135039059707527222) (lf 17114603743) (lf 17114603743)) (node (lf 1139548160517701820) (lf 747682760361295894) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 15637733513) (lf 918844280247222339) (lf 16375513136) (lf 15637733513)) (node (lf 44535120453701) (lf 1080976072298299436) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638257831) (lf 131954817794120) (lf 15638257831) (lf 15638257831)) (node (lf 3359023) (lf 2056376) (lf 3359023) (lf 3359023)))) (node (node (node (lf 4764917767) (lf 3228021) (lf 8781325793804024987656) (lf 4764917767)) (node (lf 16308920467) (lf 139646433132579) (lf 16308920467) (lf 16308920467)) (node (lf 53331750412361) (lf 1116988373153251374) (lf 53331750412361) (lf 53331750412361)) (node (lf 1080995317913796782) (lf 9298167937122211463254) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1543675923) (lf 1144021518340046878) (lf 6125057700878335901710) (lf 1543675923)) (node (lf 16711688377) (lf 7896017198347805163550) (lf 16711688377) (lf 16711688377)) (node (lf 991305) (lf 9298167918430513791028) (lf 991305) (lf 991305)) (node (lf 136905775440087) (lf 16845471756) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 8191210140077751713934) (lf 1008905279020490804) (lf 8560226081394077073430) (lf 8191210140077751713934)) (node (lf 1441187619047702576) (lf 9298275992726942973982) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1925349) (lf 8265060184905422045248) (lf 1925349) (lf 1925349)) (node (lf 3195139) (lf 16845553686) (lf 3195139) (lf 3195139))) (node (node (lf 11745452171) (lf 1135017068199903304) (lf 8707755023276515573828) (lf 11745452171)) (node (lf 7047094345) (lf 8265105209906579554348) (lf 7047094345) (lf 7047094345)) (node (lf 16175145191) (lf 9372062992111659581512) (lf 16175145191) (lf 16175145191)) (node (lf 3424567) (lf 1130517868967493702) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1204357) (lf 3227975) (lf 16846028880) (lf 1204357)) (node (lf 1062952877763674276) (lf 1117004865827602499) (lf 9076843033735778336848) (lf 1062952877763674276)) (node (lf 7181295691) (lf 9371756733043346669614) (lf 7181295691) (lf 7181295691)) (node (lf 1941613) (lf 1117024662674407500) (lf 1941613) (lf 1941613))) (node (node (lf 11476770955) (lf 3473791) (lf 8707745983091911983112) (lf 11476770955)) (node (lf 134702591025317) (lf 1117015865977405536) (lf 134702591025317) (lf 134702591025317)) (node (lf 1089988771729391762) (lf 7896026217641687826484) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16577896691) (lf 129752774959212) (lf 16577896691) (lf 16577896691))) (node (node (lf 12080816260) (lf 131954482970668) (lf 828744804740546580) (lf 12080816260)) (node (lf 2056363) (lf 9150449838557864919070) (lf 2056363) (lf 2056363)) (node (lf 9224371956932425629850) (lf 918834384776822838) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 136905775554793) (lf 1130538755930636302) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 11611185285) (lf 1135007172595253302) (lf 936849888703545382) (lf 11611185285)) (node (lf 97926090784102505085681668) (lf 9371756731943835041836) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7315693605) (lf 9150548936441364922432) (lf 7315693605) (lf 7315693605)) (node (lf 3408153) (lf 891803996086911014) (lf 3408153) (lf 3408153)))) (node (node (node (lf 2483101701) (lf 3424599) (lf 1108016360619688046) (lf 2483101701)) (node (lf 91277957943850287122169894) (lf 16106766403) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 100344827939109294114897932) (lf 9150449847353957941294) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 139104396091597) (lf 1144031961552699470) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 112711552835717) (lf 864777994370547742) (lf 130851011411976) (lf 112711552835717)) (node (lf 11437512784544503578662) (lf 1144052854756982908) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 135804116164807) (lf 8265042163909842763828) (lf 135804116164807) (lf 135804116164807)) (node (lf 139104664576181) (lf 16845438984) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 819742003734659206) (lf 107214061289518) (lf 8560172037099036901396) (lf 819742003734659206)) (node (lf 16980123837) (lf 9150503881753393463326) (lf 16980123837) (lf 16980123837)) (node (lf 1826911) (lf 1135007169977679926) (lf 1826911) (lf 1826911)) (node (lf 2056435) (lf 936833944576983060) (lf 2056435) (lf 2056435))) (node (node (lf 11745419399) (lf 1008911880586788928) (lf 1507376) (lf 11745419399)) (node (lf 98530627489893313900199942) (lf 7527172396562072010796) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7986815079) (lf 9150503904843137646664) (lf 7986815079) (lf 7986815079)) (node (lf 3227941) (lf 130852286480432) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13221666949) (lf 3178857) (lf 5534689829625983565832) (lf 13221666949)) (node (lf 167129056133164) (lf 123151745450051) (lf 167129056133164) (lf 167129056133164)) (node (lf 61028331806791) (lf 9298077843139431333934) (lf 61028331806791) (lf 61028331806791)) (node (lf 69826438291535) (lf 131956428505172) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 783713206178758790) (lf 1008913529518686238) (lf 7674728317161321299980) (lf 783713206178758790)) (node (lf 9076626847213796245654) (lf 783713201815928862) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8120967255) (lf 963869282075836468) (lf 8120967255) (lf 8120967255)) (node (lf 69826975260759) (lf 936833944040112140) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 156136825651220) (lf 864790095440904244) (lf 747680004737122326) (lf 156136825651220)) (node (lf 12953575607) (lf 8265105202209998159902) (lf 12953575607) (lf 12953575607)) (node (lf 17114587295) (lf 7527172407557188288576) (lf 17114587295) (lf 17114587295)) (node (lf 14093884496544902529086) (lf 1130511268676403222) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 15637880969) (lf 109964249645128) (lf 13154844740) (lf 15637880969)) (node (lf 5436416071) (lf 94563637772332) (lf 5436416071) (lf 5436416071)) (node (lf 16577781959) (lf 8265105225299742343240) (lf 16577781959) (lf 16577781959)) (node (lf 3211569) (lf 1130517868833275972) (lf 3211569) (lf 3211569)))) (node (node (node (lf 10134610055) (lf 3277175) (lf 7674593206973476683784) (lf 10134610055)) (node (lf 64324987412517) (lf 1008923970718318659) (lf 64324987412517) (lf 64324987412517)) (node (lf 1513262256791076936) (lf 1080981569990737966) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 132507192107241) (lf 1144046261109768278) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 12013723795) (lf 810742501865848876) (lf 936826793187737614) (lf 12013723795)) (node (lf 516147) (lf 9297969747952281223198) (lf 516147) (lf 516147)) (node (lf 1007711) (lf 1144046258828066868) (lf 1007711) (lf 1007711)) (node (lf 140204310421687) (lf 747682759824424974) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1843393) (lf 1135006073083625524) (lf 130851950936086) (lf 1843393)) (node (lf 175926223028272) (lf 7379481350381815316524) (lf 175926223028272) (lf 175926223028272)) (node (lf 1925351) (lf 9371864829330008408128) (lf 1925351) (lf 1925351)) (node (lf 3318163) (lf 101166076878884) (lf 3318163) (lf 3318163))) (node (node (lf 1417261) (lf 1144024264971190339) (lf 8707800059272789360708) (lf 1417261)) (node (lf 114912455614661) (lf 9371909854331165917228) (lf 114912455614661) (lf 114912455614661)) (node (lf 16175145189) (lf 1008918473160114252) (lf 16175145189) (lf 16175145189)) (node (lf 3440955) (lf 1071965573368102982) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1204359) (lf 3490125) (lf 1099005862830047336) (lf 1204359)) (node (lf 1062952877763625100) (lf 1135019269370642508) (lf 135255768875116) (lf 1062952877763625100)) (node (lf 15772246155) (lf 819750795330633774) (lf 15772246155) (lf 15772246155)) (node (lf 68726792429613) (lf 9372062994310682837068) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1155085) (lf 100066497421366) (lf 107761266884616) (lf 1155085)) (node (lf 134702322458773) (lf 1144037461594194016) (lf 134702322458773) (lf 134702322458773)) (node (lf 5704818709) (lf 9371765743541136310324) (lf 5704818709) (lf 5704818709)) (node (lf 9224480056519836713138) (lf 747682759421771784) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3691241495) (lf 1144021519279570988) (lf 8559964871516177481748) (lf 3691241495)) (node (lf 4362575925) (lf 900806792127774750) (lf 4362575925) (lf 4362575925)) (node (lf 8389402717) (lf 9371864823832450269238) (lf 8389402717) (lf 8389402717)) (node (lf 136905708437736) (lf 675621316220600340) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 15369281669) (lf 900825489529700416) (lf 8560172046994641551398) (lf 15369281669)) (node (lf 125907840344261) (lf 7896026213243641315372) (lf 125907840344261) (lf 125907840344261)) (node (lf 15906709733) (lf 9150593972437638709312) (lf 15906709733) (lf 15906709733)) (node (lf 3440925) (lf 1071947981182058534) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4630618117) (lf 3473755) (lf 1108019659154571380) (lf 4630618117)) (node (lf 131403384971431) (lf 136347495546947) (lf 131403384971431) (lf 131403384971431)) (node (lf 130306155323589) (lf 900815588623450158) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104127590573) (lf 1144037459110920270) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 43432789794827) (lf 900827138461597726) (lf 666609713886167052) (lf 43432789794827)) (node (lf 101717107859607) (lf 6641602572536254922782) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804653068439) (lf 918833285265195060) (lf 135804653068439) (lf 135804653068439)) (node (lf 139104664461493) (lf 666609718919331852) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 963870386419851398) (lf 963865988708352046) (lf 7674737328758622568468) (lf 963870386419851398)) (node (lf 1135012671898681516) (lf 963857187447881758) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 6510338079) (lf 9150548930943806783542) (lf 6510338079) (lf 6510338079)) (node (lf 14020088513050675347516) (lf 1062930884175167508) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 100617059360903) (lf 1116998268757737507) (lf 13153894448) (lf 100617059360903)) (node (lf 118210990497927) (lf 8265042159511796252716) (lf 118210990497927) (lf 118210990497927)) (node (lf 7449927751) (lf 963880277192065096) (lf 7449927751) (lf 7449927751)) (node (lf 3211559) (lf 108864000450630) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1006706695) (lf 3342697) (lf 7674512142180183867400) (lf 1006706695)) (node (lf 3691421747) (lf 16107724884) (lf 3691421747) (lf 3691421747)) (node (lf 61028197523471) (lf 1008901980485697582) (lf 61028197523471) (lf 61028197523471)) (node (lf 132507192090799) (lf 136355548954708) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1171593) (lf 1116982328389730334) (lf 114358605185036) (lf 1171593)) (node (lf 12416639157) (lf 1080959578684112926) (lf 12416639157) (lf 12416639157)) (node (lf 6510256201) (lf 1135006070466052148) (lf 6510256201) (lf 6510256201)) (node (lf 69826975031351) (lf 1130533258238197772) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1288063580368977934) (lf 918833290969448500) (lf 101165136478230) (lf 1288063580368977934)) (node (lf 12819292335) (lf 9371909846634584522782) (lf 12819292335) (lf 12819292335)) (node (lf 15101321425) (lf 8265042170506912530496) (lf 15101321425) (lf 15101321425)) (node (lf 140204310388959) (lf 1044920335768289302) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 127555698213000) (lf 109964249694280) (lf 1044949475108126800) (lf 127555698213000)) (node (lf 4899528713) (lf 1116987273641574444) (lf 4899528713) (lf 4899528713)) (node (lf 1908841) (lf 9371909869724328706120) (lf 1908841) (lf 1908841)) (node (lf 3309875) (lf 1130534361507938372) (lf 3309875) (lf 3309875)))) (node (node (node (lf 13355901063) (lf 3219847) (lf 891787497708060680) (lf 13355901063)) (node (lf 11363716799950764785684) (lf 1117010366271782998) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 14027432137) (lf 9150593962542034059310) (lf 14027432137) (lf 14027432137)) (node (lf 1085498367919587536) (lf 1117024664016584800) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 172051) (lf 900827139401121836) (lf 7305793436785970806798) (lf 172051)) (node (lf 1548467) (lf 819741999237611550) (lf 1548467) (lf 1548467)) (node (lf 1810635) (lf 7896071254737473241142) (lf 1810635) (lf 1810635)) (node (lf 140204310192311) (lf 1130511268139532302) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 319523) (lf 878307492667850806) (lf 828753601907441700) (lf 319523)) (node (lf 106115624304824) (lf 8264925065921484406828) (lf 106115624304824) (lf 106115624304824)) (node (lf 1990891) (lf 131954280874048) (lf 1990891) (lf 1990891)) (node (lf 3514795) (lf 1130512369127571492) (lf 3514795) (lf 3514795))) (node (node (lf 26941055082509) (lf 112161125466188) (lf 8707908145663846449220) (lf 26941055082509)) (node (lf 114912455614601) (lf 9371954890327439704108) (lf 114912455614601) (lf 114912455614601)) (node (lf 136905372803273) (lf 1144026463994495052) (lf 136905372803273) (lf 136905372803273)) (node (lf 3375425) (lf 1130538759688732742) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1335435) (lf 3457359) (lf 1071986464089030764) (lf 1335435)) (node (lf 26941189316623) (lf 5637783619) (lf 26941189316623) (lf 26941189316623)) (node (lf 59928820162629) (lf 9150404811357684154414) (lf 59928820162629) (lf 59928820162629)) (node (lf 132507057873101) (lf 16106815566) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 5167489029) (lf 783715955963707422) (lf 8781541966586139164680) (lf 5167489029)) (node (lf 9002839869819446395028) (lf 136355548954691) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1761367) (lf 8265006135112823734324) (lf 1761367) (lf 1761367)) (node (lf 68727597867061) (lf 1130511267736879112) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 47832447049751) (lf 878307492130979886) (lf 90169885884436) (lf 47832447049751)) (node (lf 4094074925) (lf 1080973872335487006) (lf 4094074925) (lf 4094074925)) (node (lf 761941) (lf 131953609785398) (lf 761941) (lf 761941)) (node (lf 136905708339384) (lf 85222083657748) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 8412526040113556504708) (lf 105564055650368) (lf 129753513033766) (lf 8412526040113556504708)) (node (lf 1026932878649893058) (lf 9371765739143089799212) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 16443613413) (lf 1135039060378615872) (lf 16443613413) (lf 16443613413)) (node (lf 3359007) (lf 16845684774) (lf 3359007) (lf 3359007)))) (node (node (node (lf 9463472261) (lf 3375457) (lf 16510050422) (lf 9463472261)) (node (lf 131403384938639) (lf 138551552344142) (lf 131403384938639) (lf 131403384938639)) (node (lf 121509793800333) (lf 9150485876150976970798) (lf 121509793800333) (lf 121509793800333)) (node (lf 9298240007368016167084) (lf 1135043453861691470) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 9961593105863866925062) (lf 86867056025630) (lf 82472767504396) (lf 9961593105863866925062)) (node (lf 135801968418983) (lf 7895981169550786134046) (lf 135801968418983) (lf 135801968418983)) (node (lf 1108007568553951382) (lf 9371864822732938641460) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1117027414004498612) (lf 1130493675819008012) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 188425) (lf 131953073610798) (lf 114359142055956) (lf 188425)) (node (lf 4362592287) (lf 1134993975838097438) (lf 4362592287) (lf 4362592287)) (node (lf 8523604047) (lf 9150593966940080570422) (lf 8523604047) (lf 8523604047)) (node (lf 139104664527037) (lf 1107970730417373204) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 11208532105) (lf 1144019869408149568) (lf 1071971067906097200) (lf 11208532105)) (node (lf 1035937878814244998) (lf 9371846803936382615596) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 6912794663) (lf 1135017065582280776) (lf 6912794663) (lf 6912794663)) (node (lf 3309867) (lf 130854233006190) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1543626759) (lf 3342701) (lf 6124994647185017716744) (lf 1543626759)) (node (lf 12148170899) (lf 136352529055828) (lf 12148170899) (lf 12148170899)) (node (lf 100949364644899552838074382) (lf 1144009971320078382) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 140203773485231) (lf 1144050653250650196) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 14026907785) (lf 1134993975838007326) (lf 6124994650483552600078) (lf 14026907785)) (node (lf 16711622839) (lf 6715425577628246376478) (lf 16711622839) (lf 16711622839)) (node (lf 991317) (lf 9150548929844295155764) (lf 991317) (lf 991317)) (node (lf 136905775538359) (lf 1130537656284774412) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 10671546511) (lf 107214463991860) (lf 1107986673470193686) (lf 10671546511)) (node (lf 17114325167) (lf 9371954882630858309662) (lf 17114325167) (lf 17114325167)) (node (lf 827427) (lf 9371846814931498893376) (lf 827427) (lf 827427)) (node (lf 1148555359906676926) (lf 1107970730551590934) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 90068884478223274941366282) (lf 131954818703432) (lf 16376070260) (lf 90068884478223274941366282)) (node (lf 44535120437257) (lf 1008900880974118956) (lf 44535120437257) (lf 44535120437257)) (node (lf 13282196222757368004680) (lf 9371954905720602493000) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3506485) (lf 1130538759554515012) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1188989884648439812) (lf 3441021) (lf 882806691161735176) (lf 1188989884648439812)) (node (lf 134702591025331) (lf 1135024762163740739) (lf 134702591025331) (lf 134702591025331)) (node (lf 132506252353737) (lf 1135039059170656302) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507124957392) (lf 9372063005305799114848) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 696341) (lf 107213927071788) (lf 7674737325460087685134) (lf 696341)) (node (lf 1564851) (lf 9297978755151535980574) (lf 1564851) (lf 1564851)) (node (lf 1827019) (lf 9298023804341949300790) (lf 1827019) (lf 1827019)) (node (lf 9150697582724241866934) (lf 1130517865209397262) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1368227) (lf 100066497560630) (lf 12349374500) (lf 1368227)) (node (lf 680003) (lf 6715425585324827770924) (lf 680003) (lf 680003)) (node (lf 1990819) (lf 963875879145603136) (lf 1990819) (lf 1990819)) (node (lf 3227913) (lf 1071946881670430756) (lf 3227913) (lf 3227913))) (node (node (lf 90671650296583557193433100) (lf 963882483530252364) (lf 134153572876356) (lf 90671650296583557193433100)) (node (lf 128106595131529) (lf 9298276000423524368428) (lf 128106595131529) (lf 128106595131529)) (node (lf 9150666052579048063176) (lf 1117004865827668044) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3522881) (lf 1062963871671484496) (lf 3522881) (lf 3522881)))))))
set_option maxRecDepth 524288 in
private def p36391 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xec49cdc0bf0f1a203a9ccc5670ccd4e5e28284ff09751f363e687b4a7170be412042898702012c9c5427d851209f418953958c02186a9c9c29102114e462b98575004d4e3e1bd82ab09564db49afd35f10214e361c1859700960fc49c5c44107454e2621f84330a1d4e062cd9380895f12bc28753878db61602162c05d26c50afe15f82c5062521c6337937e90131fd443846a78062125426186a70edf1dbc404538585221afa9c1c6030c814e061f885fea6ff180c333537d8cde1704333537b893e0a9409a53798cde4a6a9bbc66f0ccd4dd63ca87a0a6e707a418953718062130a9b7c1770b7a0aac0d5536d82ee16fc0d5536b843e06a29b4c219019d4d9e408935f03514d9602392f0a6c70dec2dd84a107654d860058017020d4d7e41e87baa6bb13fc221535b8aee19b29acc5df26af4bfc4275355844206a2261c3790b2212541c944c1898213f4261529780f24a5a9a9c68f0b4a16029a8c497072521261c08848a6930aac9a444ab8b7612ac1d942d1907a1e02167c2cf05fe0b429a4c17726914d3e3dc878d90da1e329a6c00f001604ba9a5c00b02614d262d9806503554d1e34787110dfd0eee1c183ba854701cc1df429f85460bdc14f46c3a452056209bc4f909e60d6c3ae4133826e005c09946bd8dca4b2a323c6c30ad21af2321c6470ace190a9a2c2fd05ea1d7a3e2c8630f894d0e2d885dea68316a40cf533f86ae0b2299ec0e90261215e3fa8856a6771684935418982ea00d40fe8188a67303a408553378c061912380c68f0d7d1bf637e85710e014cd60bf81bb8ba206ea999c35125194cc61c08527074d1fce44982f310021fca997c2b1111a1f9e43987e6a65b1bec37c82c709794cae0c081e3004d4c4e02e9312a6530864333532780321602992c5bf07630dec1d8532386f601a41d9486990c221a2990c25d06254c7e0bf85cd0b014c76335877aa6170f4c985531b80fe1eb63d688770ef94c6642987d190da1f4298bc5dd03524c3e335884e8f9b21d43e6530ba6164c3c03f5315a5fe2082989c37b07624c4603f880d261f21d43bd530d83c20902349c5810e5e1a4c287530b86f605dc3da880d03561b341d9530985e61fdc44487eaa60f0cf41b45305867a0daa981c31b06d50e461bc8390a6030dec1d652ff90ea203297ec4fb0a1a111297dc17503111cde3918736a5f3090433352f58e5e4bd297bc3790b0e0f741c852f58d22143a979c58707c2177a978c0e9020d4bbe2a783610ebd4bb6396854b0dee1d72975c75b05720922974c345022e0562973c3490176056a972c5f708ea1a02961c33d25854b8e19386190e754b862aa836d25bf210c42287fc8e8f1cb41aa85470eba172419785290e8e180c087442f8a8e4b72214c42909d610ba96ec72d06aa1d7a96dc499029d1da62958746821f1cac3a287470d1e167c2c041098212003c087476780121da43b352d98c1210621e1c07707854b5e39686db0eba13f434b52d58aaa1d4c969c887107d1e46439879087870e0c25c85cf07854b461af8760a59f166c1cf52cd8b120622965c35b0eb54b261328312a58f0e0c1fa85c507814b1612e82caa5870c741b652c1803a04c295fc333066a067a95ec875109d4aee07481348ec31cb43b052b9870205f40288026a56f0fc495352b58b4210f41d3486b83c208323b7c76f10d54ace7848f070a1d4ac62d4805107454abe41e8808a55b21dc3d652ab84d60ba2954c3f5254f171495247b381d60c4a3b9c7730f6502560a48094877b0e0c1de52a587060efa951c5cb2543174c121529787064a5a947c5370a822f4a3cfd28f0f3d4a7e324824688b7116c94ec7750f491cd63918734a537180c33152998e5a06ec2e685d10ec14a5e2e983bea52b05fc0dd529381de04ba948c0e9025d4a3e444883ea51b0784123528b8b9e4a261c183c2a50f0e0c2e983c2a50b05fc2e981baa507149c2398444a50307843188212a4ff201c3c3c86d0f0d206e444881a90b721b442d47e18d1e1ae23bcc7790fc120163958746800f21dc4024001800e00042c6861b0722216c4368806903f1e5442047758eea207a3e1c87d0f8549f643d8840a4f7202441e87b0a4f314ac22552778bfa102a93ac7dd10e61e5a939c2e70bfa1c7a3adc72d0eb549c6402887710a149be1a0834b184549b634f83230e7149ae301863ea4d31f74439887ea4cf078412152658b8617fa931c4df1b8d49862b885770cc5497e2b285670cc549763bb8882a4b7025c3079252a4b3172437d5257910e21e2928c32124a149560c081830625494e0f08212a4671c8c91952518e46149434f8738a49f0cec91a524da46e0daa925c7f90f2b21f43ca5249a46e0da2923c18d248b0cc410652438ff21f6e43e87daa4830e141c3850ea47f0e0c2e58077077d48f612e923b83c20cc418952398a4a053a91bc87b0ff1304e19e833b182548d612b82b0a467149439c48498b4a0e92335c8750f6919a6334856f0cd51ffe3bc87fe8ecb1d9442485628f93218c3e447c791121f1a918c0e9004d21ee43e887aa45f1fdc916c8890f3d48ae0ad922991221e9e42287a6910f22244435227812e084a912c331041d488e1b69221910e22243fb521f8a6614dc59e47778eee1e6a1b8c5330aa90dbe1b882eb06dd487628c831b029d486e29b833f02b1486670784651c71) (ReplayFast.packedGroup 6 0x50de20d94358b2a0e42a11c5c5284550a62dc802b28514f262ca93c8a84b16dc0159424a867104c306543184ba0b32a17c80b0f0601faa16c59b074950ae03992a6a85308aca13c07f263a06a2a12c44f2625508e1fa82a2a8430f442ee541f806a07dc97d5319849e4c642f0541d89e612faa0dc565254950661989252a82f4ab442885dca65b11449965415892e0e4aa09c59525f649ec1c954118602084a9d1c06d2745503e03692a6821700f4085818a889b07741a187bf0fca0ac2223c44709ee1132936c5bf00d20884227926ca7ef00ec9fb540d847e173494a53d781d24f5c99e535fa6be4c5aa05c359059950261358108a797019c9e554078d561602a02c15502e14e3e3ce815090470d3c1bb4821806e108423688231042001c97f938ea737018c9d382232735500e4458752a80307a42c053ff894a1b629fec56f0c79023e305808f03d94fee27293faa5b7172496d527f8b1a022c01b81fb014649fc1c853fb89a239aa9fcc55102e14fde24b838ea7eb14a43a053f38b420e9a9f8c5cb25114b8e03092e2a62f00dc98b53ef8b220e4a9f6d3ed1636045c68353ed8236046457940bf8b0e2182004c009017d4fae022859b07454eae2e1870f27551e362ae839080131e3400445e3904a201a2f0c5e30aba17822ecc84f0bb14fa603683bca7cf01b443b53e58a9e059a9e8c41501293dde7ba8f770a1d4f3618382d2a79310841c8538f872215741d85367904a11b29afd271269d4d4e03093c8a6a316cc0d4534f8b0e1772996c5b107624c542375325a6be4db298bc42125ed4c2e390868f0e3d49b69369324a5d70d5c16552e3a7c616fc10f926ca5b7498437c52cd8b824a6a94cc0bf269e06a2936c8130f7a06a2444c2a5026521f62e983c090ef17141e048758b7a4c2a439c51925b521be92093d090db174499646a787c61a9a431c35b25d521862d99316909b16dc9b3484b82fe4a6221cc381087121161ea93cc9087015c9e4483d80b64daa41dc38126a520e6034938e89570dec255483782ea4b323a3c72325c510be3a3842e8e7b1c8c39e418782ea061a0c5c17503150e361bc838c871f0de41c7439586f20e520d3c177034d0ece1bd83b2835305dc0d4474f8e4a1d3a3aac7250ea91d4639287508e9b1c943a648338e4649b239cc7230e710ebe1bd83ae8e771c8c39d47538e4a1d4a400c3e126a11ea640087a88f3b20043ce47f1908a1fc240bc84510851fd642288168ee31fd43b847898fea1e223c1c7f50f051f5e41e87d68edb20f43b64811907a204240ac86310291f7643987dc8fdf21f43f747bf90fa1efa413c889104d1f8e44487e28ed721843b5483190c221ba412c86d10491e1643b87848fdb21d43f6476390ea1d8a2b1c84d0ac520ae425856289e320ec2784829906e13c2413c83109e11fc641c84f08fdf20cc2784489905612223f6c82709111f5e414848885e71fc417947d58fde0bca3dfc7ed05e5096e3eb825a8ed71f5412d41df8f7e077a004c76b00111d8e3b180088edb1db400447718ee200229f1c5bf00d211441d853e18b960eea9d3c063274d4db6034936c858b0f5c16242a387060a8a9a0c17d268106262c78188a64b01a499253458a8e4d1296cc38525b11da63958768a5cf150497352bf82fa4afa95ac38125694b3e1c092ce81e7051c07946978e5e1a5a0f6c18103d91d6639687588ebb1cb43ae475f8e5a1d7a20cc3850831067e0be819e87430e041d043a787020e9a306c7310c191d1639587448e871cac3a147418e561d021e0c383078109a60c18268891f0e1c2474167828a059a3a4c72b0e9148ce194923287470e041d1439f87020e7a9ddc5cf27754bb61ad92eca5df1cb4977528580f24a12958c3812561439e031806921cd10e621c83a2a6b30c1c18082ca875b16c41bd935907594f5e0608026a61f0f849eb42178d1e1c0a0d5c5b302ee4c3c0d5421184220be410b53df87e64a929eec06d25494d4601d9350a6f701b495ec5cb254948f6301863c8f6b16c43da92bd26850a262d08288901b0d5c91e479b8f360bcc42287f0821709ac08547bd8fea1ef23dac17706f61ed440681ab26f60eca9edc41508914c5e0bb8221262d4f662a592d0a7af00ec979927126a14c3e98785dea70b1c449c2535186f2161c9a853d5a4960d9a9e5c37b27954f4e2e882b9268d4f4697a850f01e2123a1c9c37907254f3e0bb81aaa6cf05dc9d3822b26cd06ee03a817f058e06ea9e6c5850e1a4d0a9e5c4a307654d560bb9354906b4d84952482f89e220bc4398834a79316cc9b553c780e64a229e2c5870b5a17729c2c68f0b4a4e129e1c04f25e14f06016807ea77f05ac0994781907a1e0403f528780f24a1a42bc78310ae1772259c8570f0512be25984ae8fa71e04127883d0fa54ef62e283bf87060efa9ddc38300ee12e41e043bf878a0efa96ac53525a9216643b8858a773164424d86a88f1721d43c5539583f616342129394a76f1f3412753b5819e086412753b3803a033a9d8c15f02611fae44487eb05e54e062e29380a75f0cc4150536b82ee4daa9d6c07f0b7e0dec3c187810fea20f440987bb0766046c9b653ab8d1e1be29d4c5970c0619bc32053a78b6e115c1d853a58aee199a9d1c3830b8a0fe41df48098db220243de53a1865a08329cfc6eb09810e961c083a4a73b)) (q (ReplayFast.packedGroup 6 0x3e540be8f7b1daa07dc2ba850d09f60e24a41844b0f5623e433584211ffe23b47f592a5255202240ea48ed829205142df806911d9107617d830d04263ef47ca8ed50c9205240a2838107063f4c7f580370b7e01a420e8f7b03ee165497d8e8f0f5510767ca83831fd601a42df83811fa600dc2b58149028a067c20e9011039a3a9c1e6807f0ef63a3e33588eda6d606a49b48f02883b3e541c18feb00d216fc1c08fd3006e3a3c18683030796161c79a9023255e20441c98391262e0ec41d9851b083a121c29c87ef103a1174059821f0482028447650238b7e1eec42a935328423c0c06c8ffe9e6b0e047e983831fd60f2c2eb8f9500d200dc75381d7051a0a3c03f8f3520461df400393ee9f7b051c0a4817f004e55bc76a95731ef606f47de557387023f4c01b81f72ad755cc80883811fa6165401b83831fd6071c75383cd2ad555ce1c18feb07023f4c1e5883711ee1ec404482d11d4e55c602e807eaadf13ec286838108960e0cab381f90b1e23ecab78ec91d9600f4ab88ed30b620f2ca0b8836aae313ec2868381089607e447d956f1d92107c7678673121d55be1c0956d884a3f82ab5c05d28f955a61c08fe0aacf0e0c1c0956703f623ec21284231f9a3dcc7e481bf03823a747e883d911ee120c4875567aabe3af2ab2ced91daa160c17d830d04263b0c0a3830302923b0412182212ac607e475e817d2572009c76483831d9601a41e58860aac7051c0a488ed11d6009aab0c1f91d79557e0de8ec6aabb02840a841978bf607540be8027032e1602aadc61f0c561602a4ac4650a2a02840a894952a05556628b924d0e75555e19d82ad06d655563f387faaaa706040bf8240aaa31464a57554f88ea0e64205554d824604a4013554b8a6a1c9428c87eeaa930a5ca99554783ce091aaa2c381070a110aa81c5152a05550e314861d0b01550635786b70b0154fe2b885650d7d54f620584030b8a4a22a4fc347293d54ee40f8554aa73141427f84bea70719c49c1553787be0f7485551fba3ea425c1f591faaa6b06b412242038632092c10155338b4e067aa98c35f2a5f1b8c124c54b0eb9091612483010489080e0ee8202aa5b18bc221552b890e209aa94c1ad059d549e32e951eaa4b4d6412155238ffe13c2a90c5472a3f0d7c3af551d8c9206841a88242aa37145c4195519891a03caa8bc32f1009545627a84beaa274eec43e82caaa230d342a18752aa1f152c96e54c181ea53023f9c7250d96095c3f98750aa1b07c4139529f856e01d494840eb8d2a03aa3e5c0b3253d08c63e58230aa171b943ae55098f7e1f9415647cb8f4e1f2aa83c1ad0485527e29a949e8e8f14843a3427585e207c413a55058d4a49a2a81c40d085554063598744a9ff1b1416954fd8c921d4aa7dc76d0ac553e637786f529ef18b43108580a99314eca6454f586821d42a79c885294953c619186a50e71534619a94d0a9d302a4a7454ef83c20d7c12354ed831a0a62a75c5c70bfd53a60528026a9cf06340e854e58dd612faa71c25d0539538627f8448a9bf078406752498b420e92416d2490e711de613b8779105906ce0d982c8a9bb150ca50436986d248dc39d54db8a0a1122a6cc33529af14a43a244278fea109aa6ac40d084d49a619192690e71534e3f387a2a9a314a4a5c54cf8cba0d7c1218071048d53364438752a99706dc0638240a9931b243a854c78376075aa62c3290a4a183c39d54c3831a0a6aa60c699053952fe206845ca97b03d414f54bb80e2009aa45c569291552e63188804a96f18cc0568212a96b01dc948529da53a1172a59c5cf077552c63298752a95f03f40a75269a4d209daa56c307041d52ae180820ea953147434e8738a94f14fca5054a58d3a48caa46d48d1bc2137472b54a38dae1d42a50c347293f1b2c3a8549d84de1faaa4dc2570fd5526618f851b0142040c0a954978192091a3c7c78f0285525640a8798a9271b143a847f58fea220aa48c4190a1d1e3e3ca878ea91f08340f2863ca91b139c931548b8aee18f2a44c1110d8a0b32a43c0a1158552160d6824096f32de43298bfca2a32f540508df0a0db01dc1de505fa2a241b4034806720bd41b68a8906d00ca418a8a8c05900b601748a854838b2a507a9f3c3f927cd48c60379230a90303a495c547f8b7e06a2a3ed31b283d03ae0758268a8f71c142f0547980e250329d9c2a5043204e60af806f276604e29d8c06f276151de08d936ca8eb00bc98d945ca8e7503411f812b019d51c602d807ea8df16cc2c485dc889b0c7c12b844ca8db151c3ae546b80e64af2a34c15f02714fbe24d93ee8f031e043dd47c18116069c05e811d0ecd08a62c4802f0b66015c3be877b255a19ac41b818b10864d449e78257063e089411487eb0f82080aa04d2ad28114e962b893a4a8cf00b41f19414a88f16a4a2354658f760f143c05409a812062a085c5950215518e02583a0a8c316941d3545f896a4a22a2ec589283d516e2d48051074d51663fc836aa8af1f4412754558b620f6401794538b125112a28c60b03d9513e2bb85670d7d51362c485ad282e507aa25c02b2893015c03f544780a20e92a22c85700fd510e20d839088730fbc21c5441851a0412a1fc59b07f610e2424c04f109110e60258438a87b0e4c1c8851b090e10ac40a8828a6ab16e49aa543b8b7220f2a1cc077254d) (q (ReplayFast.packedGroup 6 0x47de87cd0b1e2de697d885ba8ae1eba000c30d060602d41218247032e01340a4814725720864014814500022de442d8e9903f6093c3e78859272a3e56793813b1e9a3ed47bdc2b726993a6676483cd1d31216e0a48147257201fc3be877f000e1f4412781fb1d923ad42c69466800305240a392b910b605240a392b900022de2753c2b71f6d00060de86011d8e3ed40fd842500012de60de8fbe90b701741e28e9916f2216c7f74e99878a216c7654b7983f6093c3e78859272a3f2442dc5d305451f367de8ebd1efe093c3e78859272a3dcc0278f190757051c0a2813b1ede3d14129c2b7025d02d60cb82fb061a084c1d58fbd016a3a641298e9510b61f347b4485b87563a641298e9505f60c341098197016a3ef4014885b252a2de40e28f6e96f300a474a885b03b23de415b8f4500b22de403f83e502763dcc0278f1896f316b42c1850d0a0613ec284877f05a21f4442a885d0bba3bb41e283d905463dda42dc5ab0ba6171c7ba8f7900ba160c1ec944484a73a9c17d830d0426065c1d580b50c023ef42c781890f5e216c30d84230fa22174129841b1f7a05240a28b79019e3bf25bcc2fb061a084c5bc8365028a12140b84b798a060c0c8a8875f16f13a9e74c82fb061a084c0cb83ab016a3ef40148ebd1d22163c97d87ab0cd63a9c7608ed580b64d52753cebd0b1e00a497d92ad10a23a9c76981c51d8d3a9e2d683ed0bb93a66041819690bb088c12740b59f7a3dfc2c78ed903121ebc3d88787255e02d4022804f1d52050479c40b59db200a428684fb028a112c7ea842516e22ae41c88395016a3aa402080ff1e7102d6286850309f614241e683df07ca028c7f79003202a02d4a1192b28757065c17d830d042614340a384fb02924ae4026844b07563f5476c8f39084a07ec0c980fd17050eae27d850d0292051c95c844b032e0bec1868213009a010c0a48147257200a40c983ab03f6217474e8e991f1a1f3611085b900b6093c3e681a89d3305240a392b9113b06f47da485d83f610942c6939516e22e0c42e8221255e0e441ca81031e3a3a4c0e083e51e610eae02680430292051c95c8ec91d223ad42c683ab2abe3b021d5c2210b72016c0d487b7000e519a0cbc2fb061a084c2868147060613ec0a48197075605f40c292b91d32009c2258383113a3a9c0fd95671db23b247658ec12aca090c1108ed3128207342fd8e91079a249a753c38309f61434225830d06063b5480f8fd31fd63a9c1218f95044202844954ea78b6e00dc0df81c11d4e40441e6805d11fb01fc259934e913b0bec1868213075605240a384fb0a1a4ae42258e99032e0c0c47c889d1daa407c7e984211ffe23f4ab18f0381b6091a47ec22301b63c0a44ec2fb061a084c27d850d0292051c1d592b9089605f40138e99030a065c1819567048622721d5c19705f60c3410981470606052447e83ab1f7a23e48118247048605fc01383812ade3ef476a8f7b013e55aa811cfbd028e0524ab19023113a407c7bd8221006a3e540bf956b004d2276ab18149028a033c0a381491f5605fc01383811139408eab18149028a3b6411180cf1d613ef67de95611da90eae47e819705f60c34109850d028e0c0c27d814908960e04013817f04863e8c7d595631f7a0eac76a4fbd83ee07ec7bd4fab9f56088c10f8f969f57143428184fb0a123bbc11092b29f4705240a280ce91fb065c17d830d042614340a3830309f605240a28fab1d863ebc7b58fbd03fa112c1c0802702fe090c7c495630456033c778419785f60c34109850d028e13ec0a48145032e3eac7618e991ed607f47de844b0702009c0bf857511363e2481181891f461eac2df80690cd606a410c80cf11fa02ec7784fbd9ed607f40a3814911f2108c2128fa51f420e04013817f0ada0e8c1fe83fb03a93a667618fab0a1a051c27d814902fa4ae4013844b1f420e0c212858d006e3e8c7de89c9072202244058e990f0655c27dec3cb079a3ea40e68e98928f3e3410f8ef487573b047588ebd043e07e4ab1419787560bec18682131f7a14340a384fb0292065c0fc81fb1d7a05f495c802708963b241c18ecb128e240c76783c714162724a13c0890bf610124a3c1fb07063b2c0a4814703f23af495c8ec909f614342258ec1061a0c0ca1382411d62251c10f86191255509e03485bf01b23a4401883cd11d9251e760830d05f60c0c27d82411d62087c402894691db05240a280cf0432509a0cbc2fb061a084c7de83ab032e13ec286844b11da23e4ab7c0db12053a3e19f836a91f3051c0a488f911f6009a481c9030846107c76449039d9e10947e648ed861a051c1818149028a0904ab1889d004e23f444d88ed11f122760a288ff11f62274476c0bb1dea1094758419785f60c341098fbd028e05241c08027032e0bec18682130292051c1c080270ada3ef428684fb074611240a481470702009c0a2889b11fa4ae418188ed03aa0364aa9956301763c42476c57b0aea0c341818673083b199c06d824087570bec18682131f7a14340a38503060613ec0a48ed51f2a1074013817d0ada15d42bd8f7b03ee3a3c7e990231fd623f4ab783a311ea11241d588ed12061edc956945d202219cc2ff86630dc61d72ab7c2fb061a084c0cbc57b0aea15fc0a381490112065c4865023a54a3cd61f983f103a93a3e17d830d0426) (ReplayFast.packedGroup 6 0x3bb4a148f68a88b3b847ee94831f053c4600086750c8605240a385970c8215e42bd8027005215bc9c885ff0e1e1acc78881c10212014a788c00127223ab420e8fb101b63c448178f971e0e16f4a224f119f3a16e4788944580ae20f43dd82d125524a7c03f53918b2e10dc1fd839ea5431c543a2441d8002180c338841d27224a829cac02f00563af29c8c597270618fc2e082fb0a060c0c27d866308ee17fc3a2870f0eb94a86000841d1d56094c7d88ed31d4a3f4401592a11ef2520c2ca87b105a24e44a3e944b00b63c043e68f92a7230f141e692bd1fd14a8675292a10b464e0c9c8939500ae1f3478053958b464e0c20d8eab1fa201fc3be80070722164480b939327ee3cc29c9c04d2a914e467c9847700b64af403f8fe90ef6036c2df93438cd620f4780441d84a6107480d533980ba4c44162441d80020bec186820d038219c430185c1061a0c0c20e52a18292051c95c83c5257a3ab494fcfe1079a3fe293fd27f07ca0fac7e6527f9d420f7474e425384a60fb475650339f923f4e2d08fd2a0470c341818149028a033c95082a29d5716847554fc184323e8a7aed46b01c93d167e48ee51ee53c2e2bb86449dcb0174a2a4e9380d22182401c08b08ae4e6a129c8031d5a3a4c7f08fb1028e052495c82531d7a162401785e110a24ab40c5826b027e050475c8eb51d37013c99c42539d3605240a392b904a60b4442a85e09d5710dc9c142538056051c0a2807f027e016c7b78f4504a63da274dd45d255a21442f04e939f6200040a381490e1a1c2c7f092b91d363a4c76e8fc11f0251d4a26805b00ae40ac7cc8f0b0572503274dcee11f0651d4a26805b00ae40bc7cd87cd1e193a4e0a4814725720e047728f8528ea513402d902290073ab40008fb11d261c2c01890331d36200c00392ff10a24f147ae94711d563fe426a90109d573aac2e585cf205d3d767d880011d2640cc74d800710a24f1438585ab0b623d72819c0310e16161c3be82d1000e21541c993c5099249fc2d885b31ff20e0c819527f8ef64bfc8088ff907060b4442a93c50ef619ac3be80072066210c02d81a904323e8c788501180ba0eca749ce930efa0b44003885520224bca749ce930b0e3a6c0038851278a4bcc7f593430b563d762d98fc51d563b2c7f78ff51f1e512c15c94791df13aae281850902924a247558f9b097e40bc770947328963c32755c3c3027e3d8a74dc031071220042618e9b1d8e512c98b8ef301b63ee274dc07f1d36016c7cc93931e393a6e03f805d027e051c0a4817f037a3a6c795805324fd3a6e0a2929f02120a447ae4e939d223a6c74985b31d2e06f474a945d0f624abc8084e93806e161c0a385df261e21447498007255a130ca418eab1d2a0a44026810ca4ff0e0c01350118b6616c42d785ad20223ab4819d371207640fc811c59f0d1e40cc7ce901f8c064c7a808c3831ff1401e07184009fff16845e34feb8b5e1c2c2ef4fd3886e0e7a7dec5870b123e840288f6a9d4f06641064bc7886e0e8a5bcc3ff0749240e0a3814927211a9e2c886a6832f15bc32240019f62409c0cb82fb061a084c000808509f60114286844b1dca01140fd80e312062ebc26e8bc2913b022c051400180023ab2184c0ff178500060008ee4816b01740a48145019e08fc76080058b7e23b2000c001032e00a417d830d04260014184889d00ba02d45bc8f011f46086411f8f930b7e06a447687b7079a4ab47e8818900a23de25bcc05d0b060f642d89444816b01741bd80290116215c05a8fd100a2013c7bc8f3102ea06247de87aa816b0f3405a48578b060f642d8885728952276014889d03f63fa45bc87b70f9e093c10c8bc7009e3cac7d18ef926a63e3c09d85cd252a3a9c7a84bc78a1a13ec2258fc9084a0f945e38483175d2de62c1850d028e140c27d85090292001c95681891eee4ae47e4842507ca0e4244ec50d09f6172c95283c507de112c44e80db03f63bd42128483178d227602b80b51fa2227410f9351263a512a44ec0571fa23e342c1947d113a3dca184c00503f601f40cb83090846240c7fe8051230651743d787d1049e08647d180e48613143427d8449000a0bec186821303f60c2242cc3c507d651ac7f4458d81fe3caa184c681178d00160fd8001032e00a417d830d0426143427d830910b206140ba858f283e1eac5bc858d089200141bd805d28fa0f341e98fcd200e013c1508f2f04e22e0c04d8fbd81ee1d8a002c07d005200141e280e528d63fe2002c58f283e1ec416887af0f0e07eca3e944b000a028c21189031dfa3f941f8946a8b1b21642c7941f0f620b440008197005205240a292a91f7a51f4a25805d00b63be42c68f8e9f7b0f5c7fc4b798b1e507c3d787870b8207ec014859916f2028c002808b28fa0f147de86730bfe1c541eb8fb728d63bca7dec3c500fa0394a358e9987ae0fa47f24b798b1e00a4211956d16f20f141fd83f128fa01747f24b7988364b3a42cc1fb032e0bec18682130a1a051c27d81491f0a4ae402681930396112c42c8b8301fa3c8a42cc4251f691f360a481450b1b08fc06740b5884a49fa000c0b50432065c00080290f9a2164748804500863b247de8ebd0b1a2de242cc1fb049e1f3c42c92ad272a062474c8051008a3a5274cce9d00863dca3e6c0831d5100061868303016a090c10c81970052)))) (q (q (ReplayFast.packedGroup 6 0x3e420d8253077e0e3c000830d028e0bec0a492b9041a454420d85970bf60e7a07cc0f91d591e1617d84fb0bfe4a840e840f9849a0efc74c80f8861305240a2885d049e4da477c40f99f62093412983bf071e03e41848eca8b1b113c76c430980ba051c0a483091d7a4ae47888ec900fe1df43bf8007104a0e4474e855d1db24c4c2afc451016a3ac2184c05d0002165c18682fb030a00bc106807f0efa1dec3bf800725fe2094a1a8ec91d3a3b64301866f275218fc2af8ec127c616fc4768eb081f33ec4129824d077e0e3c000850d061a0bec27d802b0f0a061474b820d01f211147e493a9284a3f5207cc24d01f23ec43c282fb061a061410683bf0b1a23e4072804f17860c244e28f2a8b1b0e0417d830d030a08347d8824d077e051c0a4858d004e03944808ff9020e27122c6c2fb061a06141068fb1049a0efc0278399176603942c689c5805605240a2805d284a51f403f855d0efa4ab40c380cf11da040c78e8f39035a50323c2cfb1049a094c1df838f0002143418682fb0a0613ec2848785041a3ddc02e802b0b2e509403f8f7f0ef6180c33793a925fe18fc97e855f13891e167d8824d04a60efc1c787851d43072c7db478580560174988824d1f62094c1df838f00561e1274ec44f08d91e1602e81c103963e2c9f185bf11da3bca07cc02b1f6209340008253077e0e3c0fb87850efa1dec97f8e9d03963edc02e80f89d3b143428184fb0a123ddc7b781c5138b01747b493e30b7e23b4776455f870217040a382fb09f605240bf931f004e0e649e485fe81f350941bd800703de00ac286814709f6052495c844527523f541c8855f0b2240ac9c98f39013203e23c2cfb1049a094c1df838f0ece017402d8f8f038a3eda3b3c02b00fd10767bf81cb1f7d0e3e286814709f605247698ea51ffa3fa401583d306f6017420e878503ee3de40be92b9088a10147e889c513920264013804d1e6203e43be807e81f3001c3b380f9071d1e167698ea51ffa3fa420e83d30a1a051c27d81490f0a3de40be92b9088a10145d789c9004e01340cc8f3101fa32a23c2c41d00ba0f4c0158149028a509403f947d202a1df42ae8785113a3c0447680cf047e3e4a20ec05d07a600ac0a38149028a10847e892b91ef207dc03f947d0efe15743e8931308a24ed478043bf84a60efc20e8ea51d3a05240a3838302fe009c02794729d3b3ec4129824d083a3a941df8fd10292051c1c1817f004e00a47698ffd1d2e3de40de8fba9d2f0f7c8114e958d561a5a20ec3bf038a1072748c3e307d23f3220ec24d05f60c0c1bb84fb0a06156c0a28170877f0efc9de824d077e00042cb83830a1a051c27d81491d22180c337841d02fa4ae40138445031e190220ec001077e3a443378603049a165c286830d05f613ec106841d088a1902748cf031d2e093474883bf1f620c340a382fb060605241218ea904423a7495c83f1041a3a540fb8b6e9d3b3a84748850d09f6111474e8421186a17ec6254f039f6209341df80010b2e0e0c286830d028e0bec27d81491e063b0402d8fc11eba1114788807f0ef619ac9aa93911db13d767e08f031d82016c7d883bf028e052495c83f11eba4e5476c931d80fe4c749aa4fc19e0609341f48ece9e070efc9de8f029ebb09347ae4f039f6209341df80010b2e0e0c286830d028e0bec27d81491e0611147e093918c0619bc320820d02fa4e429e4c6ab0e893f060158383028e05247e0817d004e01349e4805b00fe1df43bd80070cd64d548018fd51e7210849fb53c99f8205240a3838302fa009c02692b782823c727e0c02b1f823e447c68f692047520c93d93c89f8300ac02d807f0efa1dec956866b26aa3dfca418fd49e074adc1df441d87e23d721dfc3a9049a094c7d8814702923b4c7528ffd1f2600ac02d83bf202a10747e892b91ef2039442c947d0aba23b220ec05b005610841ef807f0efa1dec003866b0722157441e81a91f823c021dfc05b0056051c0a4822126aa1ee43dd87d105a2093c03f81f707be3de495c8fd0849b094c7d8841d049a3b4c80a8ea500563c0cab094751f26016c9aa87b70f764ab4168807f078a408c78083bf1206013c0268fd129063de2a3ac383028e05240bf85d3004e013c0268fd11ef2520c3d882d128ea0efe1df944aaac3094c1268ea528e705047984f0384a6093420e830d06063fa47819472aabf051c0269440aa933dec7ab547384a60934752841d28e64052a3ac0db1e0151ce7d88ed3029205141eb8803019e3c02a2acec11f2e3e3c4018eee849b107406d8fb1061a0c0c1238149028e0bec126820d02fa000433a818f0382009c7d58940a723063c01352a984863e8a788c02b00623b22126c41d061a0c0c7818f111f4610747d892a91f560932954c2fb060607141bb424d80024e44756824d08ee11ec954929f288b30ec82fc4db186d3c46126814508f605c2126c0010cea0bec27d86430e8a036c78883f5083a0c0c28180010cea1d7c0a481470b2e19042bc857b004e15bc2bb85090bfa093437d93ab10da12f415d81d103261afa126c41d06063c441fa83c5000219d40a481470b2e19042bc857b004e4e447568fb105f60514240824d06ee05c2126c5090a0612ec0148147028a07140e58fab02e204c41b2905f00fe1df43bf92ad0fa20934a22945526723b2aa2ac1f71efe) (ReplayFast.packedGroup 6 0x3ff41ec8fe48b57409c30180b5102201bc03880bf00aa16ac43a80c71d6121d605a881100e2006400d807d204e16042d181d48b57409c33885c909563fa47658f8f1ea23f947fa802b07d61e049a444ab9d7200ac25583d71f263d5c41c9018895716ac1ec8ee500fe1dec16892ff10aa17842ee87050b0a12ac7a38f5510ea3d7a255c4ab1f0640dc7e1828f2a7d3ae67698eb91d823b841ec88389d6302d40058eb1077f00ac1df8ec69d6302d402a80bf102201c40378ff91d620f5c7c993ad1ead3ac62b890270c0602d402a850306060f642d8807f05a2215433685dd0eba1614347903a902302fc4088ff8909b043c28183030eb9204605f80b500aa002c80d83d9102201d4426802b00fe1dec97f80b500ea3d8c2d893ca909b16c41ec8eb11d722134444c77b25fe4f2a426d1511d8d20462d883d9016a0154813830d06060904444802b1d863ac47608843109a4b8c3dd8ed91d9e2044301867107663e2c2508ee0911301f405a807b0b620f6402a814500fe1dec33592ff0766127c99688891ddd4cb61ec85b1016a015403f877b25fe0ecc24f866b06060c34120807d00f605149968f89111322249b6532d8b620f649898451204e140c181935328aa3e4430186710cd23e2c3ae531b8b0e0e42988c1af0ccd40ce1eb83c51fd20fac1f290331fc94a6677693a71efd3ebe22b9312817f01f405a8079017e07527a6c3ef1ffd16e62dc9355035208ac77840bf860602d4039830d00f2090403b8055001601f481381d7253249ec95080bf1f5e3e847c48ef11f523b0c1f29428817f3d349888f071e023bbc05f8ef4a62345443bd82d10cd62154954884328764052954cf931f2e4f147c652a187de40aa93dc6030b9619c43334f4da04e0f14815927b07ca3d34aaf813b1e4d4a6603e80b524ff01cc072527b9eae557c09d8f309ebb3bf47aa8ecf1f224544015808b043e3d728a8c07f28960efa815c4372561408ea2a8f88a01b1bdc169476f8ede4ee21c7c14702920e3a7e0c2fb09f6190c320859f0e893e8e0a381490af215ec013400181c603740004f8b8b92199a7b7d4090ef93d7605e877a9e07038405a4763828e05240bf8079004d15862ca803d034f4c6c97d411d845616e42299298817b05dc3c5866b0352069c05e8561023a1d8a764c3eb0b66514a75ec0c701693aa62a1815a9d4b01cc7d1485987a6216274ec5830bb923f693f88fd1f992f1e7d2900326aa3e424f9c13f1eb1271628183030ebd251e29283290e7524b6973892ba45e0daa481c89d08a611447f748f98a4a1cea44ec50d0a0613ec2848efd2566113c77c485d87a24cb23e9c54329ba48a4974478784424edc9aa455f816603921fec6e309750efe0a3802d272a510475a438f8ad615b401343098b4201141fe8bc6816b000407180b4800302d4000830903863ee2184c0b5000205fc2af8fb1028e052418481c7037e0e3c1c183be871f0e3c7e88f791fd2108401b81f70b2a4bec1e3927b07210e3e286850309f614241c78787262e4d7c40585b10ee651747bb47879f923dcc2d8945d0b12505a1c7c3d107ba3f22184c0b50002070c763424d90b651720c3c103031503e637582cc8003061c126830d071e403405a8fb100020c0c120830901f23eac2c687cf006a07dc3e9945d0f5e1ec43c392af10ba4c5c4a3485d8b42011404483a30836227477c804512064f7a3e9cf01043e3e4a3e7cf69043e3bb22c6c60326f903e67d8830906060c34120824d05f60e3c10680b501f215d447581f701423dd449493df25f903e605a80f90abf051c0a48381008a009a07cd00d049a02d4286814709f6052422280f9077d0c2612680b51d96020c48180892549093680680b51f620c340a38303029209340c3824106123b047588451043e24b41dfc083004d0c26181830d030e0904286824d05f60e3c106900d016a3ec400084fb0612163422283bf0842157c3e781f7010a2eba3e7cf6921ce3bb42df84510116087c9ce455f828e052401388f90abe27ca2c6c303061a0904184814702920114013808911ea272c2afc1f708a23bb2184c3c7077e011418443bf9ee63bd47c681f708a2087c5b94309878a4922129c30d06064aa2126c18705f60c341c7820d0002143427d8381088a40347d88303048209341298fab27520c221c7d00d016a3ec4000850d061a051c18184fb029205f495c8043088a240c01380f9030e090412682531f564dfc337830986123e4c7778f8d07a211440318820861316fc10f8ef5078e4d7c7804253925624bc21084511de909367608eb108a2087c497418781ae02d207cc383016a3ec47658fc90842035c1c18f8f061a0c0c1208ef9043e24aa05ac24d201a3ab442e80f91f62094c12683bf071e000405a8463030e00142108ecb0abe1632002cfc900ba113c2288fd51dea180c33785c10cce08fc0028f8c830f03e4756885d016a118c7d8824d0836094c1df838f00021434186814705f6140c18184fb0a1205240a28381257208349d4858d0fa63ddc7f781f70612114c3e78ef9255a033c0c3824302fe009c07e804f1e551f4e286850309f614240a4814500ba113c2288f7f256607dc067807f04321f4a2c6c58d1d9521760a38149272a4ae478840b59d5a0efc42e8ecb07a6093498985b71db202d4072485d81f210847f08fb1049a)) (q (ReplayFast.packedGroup 6 0x4ab400385950b5a0e4c0c5804702023cc20c3c229017e051438083830ec6061c7dd80592a91061e11480bf07563f4438083830ec601247bc8595008e3cc403c803100fe1df400392ad030e0e4a380c3ab1fa200c481381491fd201743808f7904160124058841b087601fc7fe877d000e0e44069855d1e021c9e22893128e0301741d58fd10b5a011c798859500ba00c403f877d000e50522d6c3ab1fa210e62ca8031029201fc2b0877d03de001ca2180b08757409c128c5a100962222114c0bf00fa409c0a48727070609441148029006200bc016876310221ca40588439107108a61288727017e409c1d582290b5a201c1c187008f9b050479345ad817e1c9c1d583830b5a1c063b1804b008e3ac22d6c0bf0e4e09441d58229204e051c0a485ad257210e48c190031f4a3e442c487cc8b5b3e342d6805b0e0201fa21cc5a108711c067d08fab100108a68138811012e0524005805500f201cc058883704163d347b9807f1d1a3e341148ef48757094439380bf204e0c34181814907120eac380800b00aa01cc1208837087649ec05881ef041601fc2b08f6b0f9e200241bcfa510863e42380c3ab04a21c9c05f90270e02201e41b8f9100b6201a41bc30d060649ec06a8240900f20dc2d9880711da210e77e87811085201e813830d0606201a41bd027061a0c0c7c48fa500b616cc403d27b11da0902380c3ab0b0e0e241288727070602fc3808f891f4a016c403804702823c7a403d0270876051c0a48027016205f40f785611ed51c062d68fab0e02015c03f88018ef60b44335885526a24aa2380ceef0e021f3602d88608b5b01f4059870101aa16b47c8805b11f90eae05f872707061d8c024804700f2161c12890270756050478c8f2f278a10ec79c86030f9a19c477480570ac207bc7e047018a1a140c27d85092566035480142518e4e02fc4f988370016012c023804910ea3a9438087cd1d62161c1d593c5269e17847bf8f390b5e1c148178fbf05724cd410c8801100e202c3e8877304a2062c1b292aa8757002c0a2885110aa001c95682d1072601fc02c81871e2a3dec7914187830e0eaa758c1451f291c060258049008e0e0c81387011ee63c9c77a858900ae01fc3be82d1255a21540c585dd04e216bc2d68fd91fba3ac47ea47018092011c38081451016001c3c1885100fe4d3c02b80590b5e3bac78682c726991c062c383930e02214426f85e08e03161c1c992ad0e022154168807f00ae3bb40c38ee88e034ab42c38393204e4d3c2f085af0e0a3ad478c8f3f031609ac3508f3d0b3e1c0275ad34f0b5e4f14956858707260e0c81393ef030e3dfc7c18f811d63180c347859f263d3a9605f89f3106e012c02480471ed63e847de8f1f01a63bc402b807f0efa001c9568187072521d605f8837008e27cc43a807f00b64ada43ac0bf106e0124023804b002227cc39382d110aa21d4752805b1d913a9616888550efa001c1c190271f1a4aa478e86030b964fbc9a78f990b5e167c7cd868f0b0121d67b98f690b0e21662d985dc906f27cc3938383017e409c0a381490ec620dc20d844110b23a9403f877d0ef6001c335887525ee3dcc7c6817d1086009c03985aa9d4b051c0a4805500b6009c0be8f6890b302fc4f988370e4e0e0c3b18ea5204e110420d877d05a2001c42a92f728de3e3241bc72707061d8c4f980bf029202c40f78859106e1ec41688ea580fe016c02b80d31ddd216681381490162082c1c187631ed63da402d85b300fe1dec168866b10aa210c9a8934f10b127ce3938383017e01f48138029006200bc016876313e61ca242cc5ab04323a92394cf731e4e168c105819f051a075a393c0bf204e1c9c0148031005e00b439484411e8a3c9c2d1820b033e0a347da4729829202c41058eb48e4f216439490271d62017403f877d000e1c9c20d931b10211c9e02e807f0efa4ab40039027012e052405881ef041620dc3938eb5a7e63dca758d02702923f9421d80d501623be40f7820b00ae3dd403f87ad106d216639488590efa01fc02e8e8b80ae034c77c4859812e409c286850309f614240a48007255a3a2c42c92f7083602c40f7820b106e1c9c7bb4e8ba04e27ce2d0888988820e9a42cd0271e8a3f240c285b12626034c22885aa8e530124023804b012e0514394877d00fe017402d80591f1e3d447bd8fb68e533d1495680070b0e0e4c3938f2b030e3dd2393c58706f201742d8807f26261dec16892ff10aa0ecc42c87270e523a2c0ba876490eb106c21d84411f4a4bdc7d048598a7216c42c3942107221034a1e48398416460a408c43b08823f322d5c1491dea3bb422084ab841602c21dfc05b001600a447640bfa04e02d402a80bf102201c403783bf206612ac2d58ec11f1e3d1c01585b1111201fa2d5c0b5102201c41df9027017e40cc255806f0b563c44015802d1d863b2c75c8ed91d6a3a4c2c28ec7270a3b722d5c0b500de015403f877b0cd64d442d58221027e3d222d5c0b500de27ca255c0b500aa3ea47698f93202a00ac98e43bf9022036c2d590270c0602d4408806f00e202fc42c8ebd077e3fa47c98f5710723e2c80c43bf817e204442c80b500aa002c25587bb05a20efc03f44ab817e20442d58ebd204e180c05a806f00e24dfc7c584ab1f1e3d449a48ff4895702d4408806f00e20154255485990b2) (q (ReplayFast.packedGroup 6 0x2d400d801900aa01fc3be877b000e19ac08080711f1e4d547f786030b82198c333841d043218f438081a88203140c00184fb0a1a142481380bf005200140578fc900ae3b2c7d88187016a015403f877d255a520c7bb877b0cd60fec7f785b903823e3a02bd027029210ec06a80b11df2082c02b84391ee900160018fb1005202fc0028101045207047ba802f07223fbc1d582531f910eae0bf9027028e05241c08441004e02c402a807103de01fc77c877f0446515a1c8c1010006409c05f8005045207047ba85c702fe00a42cb86030cde094c7e48381088216041d5863c84a73a2c21c42298006040405f8ea10202000c7c7805b1f62001481380bf1eea00bc03f877b0cd64d547f786030cde1704069830d06064be2080c00501a60e0c01487630202016c02b8eee82030c0c1c180290ec60c341208fb10292051c114802702fa3e8c00280bf204e4e342e29377020108a600280bf204e4e341c180290ec63ec4186830302920154039824104523eac080820b039602c420d8fb5006201fc3be877b000e19ac1c8855d03523e72114c5c510e1040611481011f9a2f1c0188780845305247bf8fd5005e158403f81ef0efa02c400394368203052408081ef0162106c11493550f721eec41282d108da01fc22980311de908a67b48f8d005e50bca1a41018f0e3da42b08f8c800b01f405a927f00523ec400180b50202001402a80190036409c05f859700fa3b2c015807f0ef619ac07280711f1e4d547f786030cde1704129410180aa006c7f2876300ee01cc7ae8fb8800b106c05a807d045249fc05a805500063ec405f90271d960404015807f0ef61dfc3358825000908a697e8003017e0fc47fc400580aa3fbc9aa846d1f1e01c44814003817e00140158003272a072c7634003a04e02fc0148005030e00bc01880031f62165c11491831ee60e0422080d30b564b8c228939b1ed23dfc0bf85c70c0619bc129c663083a18f2114d027017e00a400280311f62052410581c1016211044088f8d25c6034c77a4187805e00c40a480af1e223dcc21d84aa800b017401480bf204e05241148005030e02bc21d80d5016207bc105807f0ef64bfc94c85611dea4e9c7ea4187800a08a402e83a91f6200a405f81870382034c03f877b25fe4a64129889d12064e9c801425380ba01fc3be8007204e052498987290b6e07bc058841b088250d47ea418781a6094c1d49313113a240c0c38f90800b08a481380bf0b2e180c33780050c7a02b431f4005817e1704813866f0c0608a402e80290b2e0c341818149075616b403f877d000e199c0698241263e001405881c1083610ecab4943507223bb48c1855d0e4d0016813822903de082c0708381017e3e1402e807f0efa4ab41d4902725f615842ae8fcd000a4c4a2d6c01b264d0eae2e0866f0c0615f42bf83aa883b180c17d84fb109908a605a9027017e08a41fd80710b82180c337805d00fe1dec3358667043251fc7ce43fb8b82180c337830d06064be42e0866f0c064c4405a422980ba01fc3bd866b016a3ec405f83fb045201d42d6855d0b6e3b64a3e841c8b5b017403f877b25fe4c4c1d985ad09463d622d6c45709463baa1fdc05d00fe1dec97f866b016a01c4037825307660fec9aa84a31e8d0fee02e807f0ef64bfc05a807104a60ecc037866b1f2e51dc7ac42538b6e16fc7cb42298752408c7d5947e8203006400d85970c0619bc2e085810bfe198c28183030db61d72057c3fb1ffd00a67d88029017e0404057822904a616b40e28fb71f7e3bcc2db8fae8e531df43bd92ad25fe0ec42ae85b725f63dfa2d6c00b077f034c05a4253801602d4025929e845302fc05785c7001602d481385970c0619bc1df40af815e040400580b5204e02fc2cb8729001602d40258f8d1f1e0f340148f9704a616dc7d78eee815f040400580b5009602fc81381a100b64a7c057822904a63eac2d6877b0cd64d540d485bf1fdd16b6014807e845319d400580b50b2e180c2d640af801602d40258101253e06840249027017e165c03e82290806180c33785c10f0a02ba394c6030cde16b62e083bf815e180c008801307570bec27d884d0cc508a60d080290016094c0c38ef91dfa49b4783418780b6068403f877b0cd64bfc9aa8bc727c63fba080c00b016a02fc03e9027030e0684080805b0b8a0124023804b0052409c74887cd04523c6403f85610efa1dec0f780070cd650d49aa841b27523ce2114c04b1d22016c014807f0efa1dec003866b26aa519c02490270aba16540d48f7f04320044009859705f613ec301866f0cca2134057c63d015e18fa0c3c141017e002c05a8187008e07147914187801602d402392b68203171400580b50092165c0a385030a12051433a83f5258e17fc0e8871305be04bc25f40bf82020fb408080bf204e0f141448fd107be03847fe4101817e08a47d483ab1fa200c40c38f9302023fa42d685bf00b601fc1df93430ef516b611481871f26016c05f83ab1fa200c403e90270b5a01fc7bc877d0b46082c0cf800703ae0a341478f3127de405a080c229030e3e4c02d80bf1f520eac7e88031204e0524080800b00e616b4780807f1ef21df43bd820b000e19ac058936b0e03106c3c64101870608a405f8147029204047bc817d0092009a080c0bf030e08a47c9805b07563f44018807f0efa) (ReplayFast.packedGroup 6 0x4c9e2cf85990ced4c7632c875a9f9b19547e6531b8a7e35d2989c54f24814c46925836aa5f3147c97c52fd8a3e0c6c97cc0ff029d3da6395878525de153c2e48f68a5ef52ac1bb52e38e560cc477c820f09f60a3c3a452d5874e516c025820ca5a70cc435b86370e854b1e3188678a56f1924a885239865248e22e3c5c703b14ace24586dd0d5a1a5a361c34d0a861b0ca88501b869a406a955c25d059141f683e91270276456a954d22d1fc93e8619485251f41417609e905ca53f221439e52998d720a6a93fc5e70b0149ee183820ca4db0ca491c879d29e545463d3889110c140de3298e308f1f0ca43c7923885030a0418950338fc61e4a817c883204f1ddc42150238fce0aca80dc1e10482499c0598649202a3aa280cc3c50bbd405e0ec81d300d64cd280ad2292a2106ce09381b29ea30d7c7a850038dca1e12763c62d1d8d3ffe3758ffd82560b327fac11705613fbe27384dd1ca13fa608882d29fcb150c97447658a42108c39d45d98da21b543b285d89fbb0cec1b54f4d81ea3d32038c54f06c201c27ecc31d0e711d8637b87609fab18c43944fd1a7aa052a393c6310e4d0bc6178874e9f9b187ca194fc98b921c0a7e1c6c50c921d527e0c18d04213efe33092d09ea3198432f8f509f7b1ad40ca829e9f7718cc10843fba5de19541fd4f69a482043a038c0711ed23bd27dcc62f0ed13ede29f94b09f6b06b41654faf8bfa1c827d5ceeb11253ea6430948902b13e962fc86789f47060c7aa47cbaa221f2c7544fa18e7649742864f9d89e653827cdc2ff05313e6639881e506253e5e198819b1f2b1ad414d45ab8c1e1a642d54f938bf206340e94f9183b6083a178c2f1044e0aba7c7c87b0e753e360a3825f24751f1629283290f8a053a7afc0cd1ebd1f1692e92328407080c3e287989f1302cc1054f838d321ce27c0c52d0a1d3dfe2658e509ef715049744f79867e24ac3e04f77a45e056a7bac33d067e2b527b9c603041d01c60dd884b00e2082a7b5c56527313da6a3c884b00ea059a7a2c30705f20c347a24f63860e0be414d4f5f8196009a3b7cd3302322bea34bc2610d2d00ee3b7803a9ebb241c4858580950b2a1454485809eb3098435692d69eaf1b8c9ec4f5584be009a7a8c33124764954130858084634b9c1a482309e9b1a641504eef8dea3bba7a4cf070016011494484089e8f012c2054f45a4aa50041894f3d867e0cec57d4f2b867a3caa79cd24b06dd3cc6a6982b29e5f06340ea4f2b8676306a793c26106253c8e1c0838308013c7e189925503ca160277cc3311df13c7603a884a9e33066c1084f1592564ba2788d22f06cd3c3600e81349e0f102c200806d25113c0604981ec9dfb06641084ef9841e09ee13d831290cb21943544ef58a9e0d843b04ef38d5221a44154ef18cc21602777c6ef0b013bb619d924c9dd71ffc1b54ee9867e056a772c65d0cf13b861ac83129dbb047c29e81589db306540ec4ed383c24892767c5810dd206e416546e98dbe1ba42c04ecb84ba502a764c18d03b13b1e198819b1d8707841074ec18cae196c2c04821878e208275ec72525a90476030811c9d3b16cc74e4eb9863a556275ac32529293ac61eb933884eb0c7c13a41878b0a061a0a4c59302913a5e0178e969d5b1194a814ea5864252ba750c33129853a6601e94129d2301849b547d786fe1f5a3f6c37f0fd912261bf848884b705ec12d476b82f61daa0efc17903bd3a36192887490c3150c4304837868e20da394c3330e511436194850c9d1701a4a3f4bc78a3a53c24f9c3e326e100ee01d93ee9243172ca2f40498b460122481c5a507211d8e1c1876291fb0ffc9f5487d80f221f2476c051268122761a6922d110e150c43081590d8a044425f488986be19840d8926690eb148caae48718a460dac925955c90c30d343a8484d865214943ca887b029e530491948438a3a03fc194814e907306b499f48378a76528a408c6df0dd2556a403c54706b61d72400c52708f2156a3e7c65d25dd1f3618082f5041d1f0629e811902b11ee6059815a8f1b4b4c3a8478b86ae52123c2c54f06c21d723c0c40d0a3613c2394c6b30e851c9e18382f7031a083a380c243048e0234a5d45ab866216aa2dcc33105ca06342d5d4ad2985157618e94a88a1b14940a844ab8c761da2236c35f0cba1d6a21dc4a70fdd10e62a0875d0eb20ce4324929d02b51076370938687f70d842a792ef0eba19649c3420b86c24f92024c0490416067a1fac431087a143a15ac59f203d0ace15a82ef05650eae02d935082174ab40854391809e0e9a129c3ff281d08a627384e509aa373a0c3c5af0e0e177a0a4c2710315040600592a4817f1c342ef400380063ab40408000815f02b431e40578b7e01a43359329035100a606e81d0800b00f42ca92fa8007409c05f80290006001494f80af1d31001603e8005016a01cc07280bf000600a400280b500ee409c05785970b8a0f1433a85ff0a06142402b8713097e0eea02bc3e31f69001600183c5204e0a240708e9080073ec40149027017e0c340a38303029200140c3800307061d8c1fa9423048249ec7d58923004e015403b80e106060c341208fab1242249403f877d0ef619ac3c580570b723e7202bc50d0a0613ec2848ed91f2e4acc3e08f588007409c05f8029000a061c057867500063ec42cb8fc900ae))))) (q (q (q (ReplayFast.packedGroup 6 0x575627284db09c637226b6c5170a2a35b2ae9d22d25d13d5692a8f550625574640b8554a53305f40c19298ab9f1394ae7482d863a20b2ae7c4db16914a662bf856d253115762ae831d2499573643d8746ab9715543cf815aab93139426d8d84ab8f145c28a85131c01571626895c389ca136c72455c189a213946c74f0d802a3c323e5c887245a07841ab87caab7f510c9ba8edc844b0d2411255bd9d1a56ee9259392ab7315f42b586be9ed30d847b455b785ea1d72a3fc10328fe510aadac3490f81569e0a295a702cd559e03a84bca86b040ca1a9442a85f095c19080fd1fca50bc13948f986521e5443d850d11f2025cab355b38d42530aad7c7930fb256baad8c5231d4956be19080fd1d4a09dc28886990e89089691687e30fd6055c11282acab5b095cabb476fa7de1dbaabdc3452af5564e2d386baaad3564cab48ce6ab271a7cac955ab8b4e1b02ad4c5a3033d569e16083129f7b0b947de55a586c2400ca978134ab2f0aec17442c18582565a927c33b249d568e7cc8f8aab43152c3af559f8306008c00c813105a5567631b86b10e853da60a2872d24aa3da2acdc54b2a3d565e0779596ab3333442658cdaab2f1a54134411f868a047aacac59f0d81521608b9484a6e70d1c9b9545f86ae517aac9c69d19a14e169c28158ab230cbca69c34f29a5563e12b94c2ab1b08ac8c5558b862e09daac2c6992b0956265e38e1ca6ef098c9bb5587863a1ceaac2c6c50e2d55fe36e957ea0f741ec1ea9076ab071a6438b55818dba1b9ca7b557f8dce556a10dc21b05591a4e2e78692aafb3f94365957b8f463fd63f38ff4aaf30d141a68d42aaef077418f87be9feb095c7fa55758aca168c035535b8ae24d6a9bbc2df107109be1a69377299108063e187bf04de08029b5c7a10f4a1efc3e4825526d608b2a05ce7928162fc2255c33509553ce679c8ea4a7930cd49e45573866a0c4aab8c191042149fe2f7927eaadf08943f5556d841a180c2d1863ca9870c84a619442aad74dd475255698d42394aab3c60f0421526e1a1949aaacb0c843ec87df0fd61ddc2768ea4a4eb49d4752556384ae1e6aab0c32101fa50d4752555f86aa52a2a2bc351065a515aaaec34129e150361a6940caab309941655557835a0d5c80d5555835a0d5c93353bd86824ef2997c34726e61b5c08d932eaa93095caab42178e3e085c390552586ba15d42bd86632771099e39782670625542e91688870f95541629d853f1c4d540e18b94c0a6e714ec9b954fb8d321cf2178c25705e153cea21925d178d53c69888ea4a9bb05f40bf81d2a9a70b741bb5037a06e39eaa61c103282d40de81b8c74a8eb046ca3a42f18e4a1b2c17854c186820daaa5ec62f0e8152ee19d83411a8518d62958634a96317ec340547783a651dc0eb54af8a7a39a2a56c68f0df552ae1a894a985ce0dda31ac63529471ac43a0476186b61d82a03c52b0ed21d143118635280d4d3e1a782db06ed0b3617b82cc90eb0d649a747d584ae1e6c43a426d8fba1f520ffc26d03fd52562fe81d6a9130d5c0d682db29121e9c44888612a221b143249524a9130b6c1a685431d520564059811127374e6c3c55485868a1f8c91682ad02ae06840598240a7370c1c41c423984724e6aa3fc7930f2e1fac3ee950c83e307c43f55477808654caa25d44b28a151d61a386d7265e20daa39c33f06cd51be15e8240a8cf098c189545fa45a221c7d483070f95515e0f0925b11161e843e554558b3a0842a25c79d110a4942927d44b249d514e2cc86c0a8a31494752544baaaa0d9aa21c3210a3e040c0a754418a4a040ca82543d8f2a50ee3fc8fdca4b70ca4292879510f6496a3e5c34d0f950ac612b888b111a1f6c3f38277027a0ac2a1bc7931d493b761a28edca4b7143492d873aa86b1e5c3ee8272823f047c29e82b129a60562a17c7dd0f4550a62868097088d50960ed87eaa8430d441bb5417a4ea09daa0ac8830eee3a9294fc52506524a7c2865413a82639fc3668e68a8271b2c36b8e64a6e34dc43fb4ef18cbe3bc298dc793110e4c6c3a8540f853a013414d4fef8a860d340ac4ea9869a3aa23facfef1b8a137c6ed442988521fd43a3540d86d648bc7f2540b8c32381aa04c3b50811500634c94bca7ef0d0429f836b244252829f7c11b022e2d3a9f5c649016609129f2c5770ade1bfa9ecc59f0c7d4f162e886fea77b3eac3a953b9830205fc1215179a34e45e40fe90c6a76f534c156522baa220d342a1922aa02b40547f253b5836209129b9c6d70ea94ade39893728553221c95b8725068a48b44438ea9055202cc3f581db048d4eb60938121004d4e1e307938685530d1c2a1886105520562793c72f1e4d4e761999500a737024ca28539989be39127b4c52b0ed2188c7b45395891a143a9c9c31906d93ffe1ac8ffe9403280450280269f53150c1a6922d110e3ea29c8c35b2a154e3603b813483670d640d94ee184ba3b829c3cf8f0f414e163d1879102854df6448875480d7074c0ec806b25294dde44887a70f814dc64438860a6d7068416541a582564aaa0d1c1a5034653ea9a1c34b26850bc61a188870fc60bc43f553698a9a059a9afc5f70e414d4691b92329ffb09747fe526d81fe49b29a7c54d0256059a9a1cfb717a54d061a1834b1a854ce63bb8890a65b0d541bb53298bf21a0294fc79d253d) (ReplayFast.packedGroup 6 0x16cc02d93cf26a60b149d985c9086e0eac10c8ecd1dc64d243b382a50e5a213c97f9323093e1b3436b866902720b940c682e11802092c6d241399f8e072c75d81391df63aca75dcebb1df701243404ee380b61d9c1528f0f1dc601fc0168f41051a012490b8e9d109e4bfc991849f023651a47b04ecd8b661cbc395877b05a24bfc42a93230bc2177438286cd0b0a3b3481c4437a76617242e593530e5e1cac77d8ff726923d4c21b82d110aa061c2f08ff30e0a3b361479592886f01bc02d876700fe3b34016808d29023cb2162c05b26aa59949a993b3086e215416887672cda172c1628efb01aa3b32162d3b32cca16cc9a9805b26aa10dc427885505a21d9cb3685c925fe4f3c1529323093e16cc9e58141058a3d847a094691e1d59b678480d51db510de02d9355276616a41c096651f8e072ca1f87310a161cbc188850109f21cac0be8e9d2cda172434990211fe210dc32288451e5e40b43889592acdb3a7402d9355276659bc2e5966cacdf4ecc2ea92a1204159b69d983ab04321cb42ea86690ce23a74814566b90261e0ca385669806251c2b33c731061e0c1439685cb28d6090433656659f8e072c80e546980de03a4a3456598e5e1cb437c86fb093e0a94b2c56618d924102b2cd3252645595e2e281d6aa03160c2ed547d81c6403aa37c7310e5a172c336543f83923f1a9f1c5c90cd94ece398872f02fa0e042d485808b0f161c2c28fdaa6fb0cbc3a252fb83f24bea99ec2e328413d462e085cd03a93a662d985de96f30cfc18b825706ce08943fb49f38a860d2c97386530f4e4df2439c30728dd20f623e86330cf920be3968f5090170ccc29495008f7b1e5443d88732465094e198923b1f32199a0c4c18904a642822c8c59107ae0fa49034591a14e0f3c85040df81be481c1ed91ea84a70f8c8f5418987920f5c84b40df87520f3cb30405981be016438983c5031242241eb91d5277616420c4c253039a071c8ea917f235e464c1e785bf23b20c24a1f91dd219a06243d5866b1d22036487a40df80b21c4c2f880df21120a260228b7881bf1c4c2c880590e26037c8ea83f12775037e389805d0512037c8c9428980b21c4c38791df0be217f42fc81c1235e45fc2c9802f28fa43340258289074647740fc80ad1771037e02c871301be1dec33592ff2646127c2df8713235e3a449b68e8b276643d206fc05d01be204c3de91d9287e1d9c86647bda646127c9f190f500de057c0a0933d2251037e2df87bd01be43d441e91ae8ee700bc03f40df80de1ef40af814126da44a4152929080b31c4c8e7870f23be037c84489f310161e0c018965900fe017402c91d522c217f49dd4591827e4582256c82f09590e360a0912881bf1c4c8d796590e261c3c8ef91cf0b22595c06f91d901ba4334210838d10161dcc74c53238b7e4c8a74cc1cd283e45fa06fd6590e1e1c4cb2b91cf039a45fc74c81f701bd596638991cf0b860f14b2c566387b60f3c8f55661a3ea0f24903565fa52e0902b2dd3d5243917c6b2d870f0e26166c2f885eb2cae371ab2ec79524713eae7d594f4aba314d4ae894f4acb71c4c2cd85f1239e170cb2cc3c907c642249ee91d481bf037c8665075a0ea0f2483b5657a39e12548ef565597c218646fe565389fa156a3c6c5350f1959465db84db17654bde19692f6ac9f02b4108564d8656582c1bb564b88f65926293935d0ab5591e1978742ac8b48e49ba8158ac873a949ba87c0a8eb095ca3a5641868258fe2aa8eeb108d58f61978fb8ac770d7c3ad56398b8a0eeaa19c623286558de18b836aac6b02ec94e559d8642053a0aec34d02b93e4e1728f9290bb018c42e4bad86362eb2a82c3352b393ede29a950482930d2c7db403980720522aa8c3212aa1248603b892085f70c34001860f05f6084a9dcc02f23051ed603487b48e034ee438040bd80be02f23f9c3470fe54f5e03793d6aa2701dca89563389c6136c6a94c11868e3042b10c31b2c41099e0a38266abc357843d05631aba620fab14d629016158be26884e309b6370a610c341067a0cec610562d89ca2b12b15c29b10920a62b14c01d020d589e1928150ac4b0ce41894bad864a2eb2b11c0ab0749133626689d9098e275a7c7c31d1f1d133626684d714952e467468b90ac434c440a8561f8a6a14dc2988b56ac3b1e54421561ba4ba1d1ab0cc33f0f81489e426850d060e489ab0bc33f260558564208554ac2701dc1e0479f8f3e1552b08cfa910f1474e1a68ebc9bcf13942718de6a10341fc1e59080a39b47341e691d2ac1f0c940a755d1aba222423c6c78d0aa9583629a94f4ac170bfc17a829aac1314d41a092e081db03b4083560182fa5802b03d45b080958161a08ebc975b0ca45d64ee1828a3b82438c32510e1580e18d8150ac03060410755ff8a2a144c62355fda88e111a36cc8310db157ee26d8daaabf3044426055f78c1e000a6d7c4e51b5d57d60c9804f053d57ce9179392abe3136c2688d7eabdf136c2688e4aabdb0d3c1a89284abd70cccaa08748abd314ac2214f0b8ad23c2aaf3c6290c5e0e9aaeec17d2bb957960558026abc715b42bd8644832f15940cb4f1f86623c7aaf0c79502a1577e6b58e8d175557760bf81d0abb71e5474655d98b420e7aaebc35b0dde55625d7c425175d3dde18e836a8f3f1e7c0ac4287867e3dda13dc28704f5)) (q (ReplayFast.packedGroup 6 0xff237ec385070e1bf23cfc537068a1e7a303c54913e2273c45b8451089e48aa20fc41f092a181c1c18ef70fda0f247fc4ef78c0e0e0c1e48ffa8fdb0e0c1c28381070e037c37ec5590aae143a303c3830702598c37e4495883e0e0c1c084950c0e1fb477b83db07ce47940e791c89def181c1c1838123c60f8490181cf23a11fb620f860707020f3c1e483d523da073c8e546078c0e1fb2771c3cd214d14c63078530944315340b847eda14e0e0c3f683c721411fb61c090968c0f0f8c3034495892a1fb4528485590aa48e2508c25d066253b2432d61b1d19200e196955e8fdb138c20f47578fda219226bc17902f61efa24ac41f09ae125224dc32b2679125624a94f308c21ccc2bc85730ad6009400d80130afa00844b480e1016a126c500852d145a10343ab860f0c323d741089419000e24f4920880310431e4c4214803a45a221c9738149119e153c54d47578a4a109c4a3449b8af215cc2b5857d08fa2a1220fc49b0b0620842bc85730ad615f4510849b0b06294407f841f004a004c083913e8b0720843ab8583065212544fd8a110ff205bc0b589a91d1e2312298d02f128d0ff61c1838707f9126e20f85250a62200c24d8821070221043ca887b0a1a251c04b860f145311dc22348038b06200c4208a118f2a21ec2868425128d200e20f85250a631554299853109ca28e2298c52f1421126e20f85250936200c2aa852f0a61126e2c18841093627ea298c383070e1554298853513fe0ff450d458394523bdc2c1841f0a4a3b8c50885552c3a210277bc41f0a4a14bc771855510821e544218a29904228a42418a569dc728a420f86fd1dc62082514c41f1ded28461c183870a6214cc29a8a2907fa290a2c1c41f0702160c8fa499b87060e04a13480389ca28422c1c41f0dfa266c410852507023f847f18efb248214bc2aa88410f2a48e4286803307020e0c8f585790ae6120c07180db212e43f48db880323fa160c75892009df7107c37e88210e6611dc29646fd9dee156437e4ef7870247d24cdc41f1042266c771c5790ae615ac2be8a2189062a124cdca8f0e6615ac2be838114a21ae434e91f28eaf11cc3ab441f904211841c1838108023b8c2fb899b0eae288420f8a1124da27ea510c025002611841c183810806100477185f7020e15f4399856b0d7247ac8ff913501ae126487e84511441266e23083810706100477185f713362a3c9368a509dc7266c23083810706100c76f8ee30eaf149c3ab4ee3804a004c08387330af215ac1c0863d1416295c20f80ff2262037421190b89dbf15e42b9856b0afa2a1276dc4d109b6292a53dc4e509a229ea766c4db1d77139452f4eb386521e5443d87650a19266e26d899a9d3f13944ed4e9d9462119450549db9422119451c499b88c20e041c1840109ca297c2fb8a5692f713944f248219042276c42cc4db13ad107e210841f1f41215692e894689371e5443d9239093648ca410c9d7065205bc0b5899b116e0cfc98888428f771a6407a87c48ecf1cb42a392408eaf0e141c09545088a183c04b8fa0892b125424b87c48dfb0e047f08fe30aae4902349c8b725d225ea303c38307020fa41eb91e28bbb1c5435d403f807e3d1a2edc6030c0e091a2eac5650ade19020d3c05d005e069a2c3c59303ee216ca0f45838eae198a261c8050a5205c221bc52926f90eae37384ba87270ca4926894686230fcc9f442d1a6720522162d2972ccd00b626192710059061e0318451104104e62fb8f22817f1cbc39685d105721bea024c04907a60f347e740499d460f1c74f4007800e06f47e340079f3e50fc0038eae805b1c3497940079f8e1754b32802d0cd6213c00383d90dfa3f1cb32802d0f760b44335884f000e0f6421b805b0ece3a744228edf058a01248124007805a19ac42787b7000e59942d98fc70e5e1cac05f83930b52061c2d483810e62142c188850109f205f41d5858502723fcc1f586930bc21c2c81c40bf817e0e4e2ea85870b06176c01883e509be0e4a2edc70d1fb5160e1f68e98817f118405f8437027102fe21b85b30b064a848158ff3078a02fa2c1d447078a0fbc74e8fec87570eac1f585dc87571cc428583110a0213e47f390090d26402c38385da805b59941f6802c8273160c2c2902520124a847f9402d9f8e1754b3281390dfa2154168966900b6599409c8fb310aa0b4442792ff26aa4d4c2d993cf054a0eac10c8fd71dee21649a48f4f00de51bc7e59323093e4aec03f802d1e5121667eb87310e5a4f8c7ef46fd8b0e21622eac72f0e560a3cad5413982723eca21bc5a90e5e1cac0c3c28f0d8104e602d96650b663f1c0e593550272061c147828d205a3cec2c2802d0bba12cca38418780b64d549a98f090b520e042d993cf054a1cc428583110a0213e4396817d030e40c43498ff10baa1d9c76d804920423a7442792ff2646046c7ad806f086d17563bd82d125fe215499185e1093e1c1437e418780b64d549a98f0927661cbc39586c5269217547ad8073086e3b6c3b382d110aa061c2f0902d0e0a564a21bc05b0092023481092b91d3a03a442a8f3b05a24f0209cd66526a64ecc2d9805b279e3f1c397872b0b9210dc76687671dc604e474e8187058a3aec0248eb31dbd3aee397872b204a3acea3d9592858b16a4398872b051e06348128edf0882191209cd6651f8e) (q (ReplayFast.packedGroup 6 0x198c28c846106e255443ce88470aaa136c54a426d8cc60f64136866306e2192454485350a323af42aa82eb10821e544aa814e892b425c48790a084db198c230826d0cc6154424a88db13d63bdc2fb87d8870f136409c83869def11841c1838111b610044f548db88ce236a551c41f15453b7e9a3875c8e0f477c8ed870723c1243e1e590aa899b15e42b584cd0c81015e4878aa2800b015c3d580049d77001c1074ab387060e048fa920707964842555d53723f52a6ea9d8e8c94bf0c940fd81508cc715e42b98a5f0cc52a5628180f90a6a29b252fca9b0a0603e40128a9514bd2a6e28184e501f12a562818a8f89b603e2544c41f15652a16197837694e3282c90944cd8a5618fa012c4cd06e215e42b980250cce4bba012c4cd004a006c06495a50415294642387ff14730c6c7ee4a2d862e3f7250bc7a113b71e54aa849b385be54a2266d3f906aa0ff4266457daa763a92266c35505ce0ddc197856b0afa1b04a978faf09991d9e1c2838108c2110c74e43fd8656242a166c2dd05990dc61b8838307020ff43b384cc84d30d7c134497babb62102467c4650aa90dc61b887d989ca0e1e20f8aaa86e30e1c1b2855102e205143ec83d90a22233c3ca884109ca276c1b88a38919f0e1c18d88ce91b7107c51f40d981b2075245bc16909ca236a1c3c8b7070e120c2a88f4712f5258e1b0952e916f0e1c24183fd09990e1e45b8355070e54bc012801b02d204c44b189b2870f22dc50b8169070d285e9768a7a870f009400d812f070d281619582e3265926ce2b985f91dee0b9c33f865d00d5262628b8515142d0e1e1c183872b8a152c25e4969903e55424b1c35b05ba1b94166c2cd29a524f61a4964292170b8c1bb48e1883e2382467d2f91d7521fe12b95608fbf3e6c1bb47d98e5a4c4a39bc3350c621d0a2c1c335297103e64b180f913660c6c00980250042006c5448f2d07b22804291814f0f2a1fe41b58a89067a0d0419f893d15361f3c46743d988fa09b6295858284630f648e69084823f077405d823081f315e42b9856b0afa2a1408f8f0312d20b6c4c4825701f1054e318951681f3047c78189690642258c07c8277140a054a07cc11f01f2054e1738a8e81f31f7443f87df0eee3c0c4b48963140a03e491c8ea5152a1444a8b40f981f23c0c4b483210c1e18c439b8a9481f3047c07c893d1e0625a419089630ad60094009890b033e077417382db020a2a3c4c48257068609b450282770fb21f7c3f5877709da3c840fb8152940b1a84528426d9e3609b4139411f823e2a541978f0312d20c844b18a051dbe18c43a195170a22053cadc8793245a28b2502c90b1dbe03e449e81dd023e2a541978f0312d20c84b1e932d06ee281454d8339069e3a343929563131128b699694d306ee2a6c4c483531fca233a08fc7331e5903e607c8a9b145a0d447818963004a006c0098169119e150408f8377065e2a5491c8793245a0414974898925da29c40988119221d09a632e8246823f0b6c08f8a8f1e0625a44c482572b66294208fcf031fb603e454d835112d2258c1c18025003654bc16e8a71026a05a44c4811b119e095c88984a1023d03e61a8826902d2233c2a1834d05ce3c0c4b4896306ee0bdc1978a950a4a5914b218111022e29c407c898884d33cb4547874b0e4a0d4478189690642258c2b980250afa1cac197934f131209a437d8fdb04ae0d1c3658f3f06265094ad74fdf8c623b0a7edc0250026041277dc2e11df53c0e7ed82e30656009400981071e5a3c0c17f83769fb72a3c26f8a509ec348dc7474f5d86be499a411c2d510453d6e18e8f789e071acc199829c87b342041ec83e52391266e241899a95071a7441646cd84ae1b3408f4a65870a0e0431d80ad24f1292e925814e941747d421290d693ff0c747ee49fb86364c124ecc5f70d0126a6172818d053d25ce4e480a111ed258e07f8a5092ab107c07f8a64918b107c53248bb87060e0406e8402916f140c4d988a589b626a23b3c5f709061002303c79d0f01140e30385030bf63d6a37ec8050e820ccc35f4583870a0e04a9645038fda006c1c28381070e160c395852914163d7440585030ece143c29785450dfa05bc45b953d00fa037494188a514362a0c47389c314da25cc28d833f2c852296452834d12aa258c4ff8a4b135a0c8428d94f0914b22ec46288a51162146c190955c92ab0d344aa89fb12be275e291964292ab046407f9384916f22dc4f889d712aa27641a68f608dfb006c2c185290dfa140e2818f030ab53d767ad85730ad60e0c1c085ff09023d72505c5290e560e141c38a0a8dfb1cac37e4fd78a523f2e2a3855a9ebb022420145838fda160c5514f5b87060e043039007080d3d4e0038f7d2026408476b944d1f59181e3f686071ea61bf43958f5a9ea7006c78146078fda0e0c012801b1eba3d4c2ad85450a92276445b81310232459430391689ec3147cb214f5d8fda151c7a9855a9eb7160c4f54f538a523c3e20f89ea94170514787490f941618644874f4f8a8a12f27a3c4e309ce2a3a7a0c35126193cb620f8a948fdb1fb4796458f8b1e4bea79dd1bb07c246c2796c3830702037a794c5291e4715142ad400583f20012787c5490a1d1fb607187ec9e130f5c1f683e323c93bee195932c9def15ac00988032abe0cac0cf47ed87020e0c0c443fd8a96) (ReplayFast.packedGroup 6 0xf841f1901d27ce3aba016c0d1118a41040169439203900b60038f871fc600f47e3872f0e5616bc38583e1005a4c3c979903d1e86214414880e90216011caca844a81a30c242e2901d01a20fb41f3947d1d5d034646283090ba617142d680071f0e40742c480d1208116b6820901d0e163e7c28083050616141c7b384bf05a612941558d37027a212438b4309918a41040038f870a02141c2d6901d0b120c247f5884f0cd623547b384bf269221f47cf48d5918a41042d6901d000e3e1c2c4830901a33fac427866b10a24ab40688eaf000e3e1c820901d0b123fac42892ad005e062c13581411d363d0a068cfc7000e3e1c0e18f9f1f664d4ca2e8f1301a23b9a184c8c5208216b480e870b0b5e3f1c1f683e71d5e403c03692bd06120a8c81a90291e2654040e1884f1f3e19ac1158061035116b6398872f0b3616b495248c58b9e23149ee8eae918b4eec09f8f66909321247a140598b921cbc39692590e06127c1d983d500b24072225cfe32052001c7c3830f0a160bf427c8ee7042a112c0fe8bae917703fc0a648b7860e0be414c424d83ee0932458c013014e5792455d5f10d25229600985a3203d2166007934a8fdb004caeb8ef08fb311a42328dba8ecf03240b846939b02132c6c5466389b62f92281c0f5243910160a4922925cd0e1e3fb8e8e84db1ffc4ff4139a5be009207cc0c906ba4a32009c0130a0603e4202850301f2004c09c8ecc8027140c1c3801304da4bbc0b843878a06004c07c8387114915e607f960e8ae70d74a4b438780260e1c0b844cd86320daa1c3c0f90a3205141c3872b0ae614d4266852b2482153476d457389b629b21c3c38701f115ae37589b28ac3151c3ac44cd9d3a1554420879525fa295a012c31b2981006e1ad875e802713340b780f9003609b40098aa7004a4b742a58a7a899b05bc28c80f88027006c0b488d5069a05bc07c85370ac2004c1368555107e48b4443815b01664ccc26689408ac3006c009816f01f23a745328aa2899b05245184385869e0e12253c355150910ee878958d2389107e24183828037006c2b98013065a107ca69843b252a09b417385f90cfe038c0eb4443822e1e7a21dc013065a52aa20fc16f01f21f64009816f01f209b431884050cf9004e0b780f90026107c202c4830809107e52b816f151d10163f68858870f136c462438585aa50c21c0c34d0f8103562fb871e80930cbca54402186aa1d6a009c021002605bc07c83850702012422280d50a560e1c46243838bee19fa024c8bb0043004c024802101aa1fb447b809702de03e41c283810a320c9420f815113d61e4c29595e9245a183c00192410a5e05a427286932b22279206ac38507021114266844680431fb40104057864a4be2010c0132c7a3c3a009c16f01f2015c33180570fda004c01080b112e6435a02bc3830702015c044840480af015c06a83810706100c0e691830af215ac32080130702008490980b114161d9c86b40d581aa17dc0b78ecd01f10356136867e80af05bc07c88e71d3901260b780f900ae10ec3f6844301aa239c2bc872b0ad6191480084a70ac2012447d44438af21cac2b586450cc623dc4f589c90c32400221dc16f01f2015c13687ed061e0c1427c872b0e5a0e141c08443088a183c45d88f713d627c44e783270a2e1cec43c88870292249c069824681ab13e439585790ad618fcaa2843a80af1fb439585790ad60e0c470863f00ae277c23b88b080af1cac47085790ad618fc27c8385070222dc39588e10af215ac31f88ab0fda09b406a80571ea523863f6872b09063c3a455c8e10bf6036c39585790ad60e0c31f88ab0e56238423b805691c31fb400388f713be19d47c3902903f23eca45bc0d5089522c602b88ab9fda09b41878305048e40847828fad08ae088c497476783fa23ea2b0c007230607e47d34049800e09b41c1838108ca460c8028fcf1fce3e9c22b842503f23bfc76880d100923a8c02e8560894f28fc4fa861911fd10ee2bc872b0ad6191427c876700ae40021b8c30f1d750bae1a0962084db09b428180f882731fb409c885884db19241b882eb04da129c4c4960508763af41a6816911c1129e17583710c92146425396050875129e197851905d60dc43248ebd06720d341a3816906ee22ac16e88b6887709b428c82eb06e214d43248ebd0aaa0d341a584a7087622c448f890f819221d2175c26d05d6198e33189f508d2273a331c46508ce2722175c2eb04da198c473c1391d3d1176788961886e30dc44cd866286e30bac331837113e209b450d846908ba198c1c08ab301ba19bc538445d87060e048fa8ee3240d0bae331837108ba0bac2998a4285d7198c1b8826d08ba243c4e182eb0ce214644aa8841108e1e543ff89170662257c19f833d0676239c4a58995028a078475d880c92bf4c0c4e1491794363a3448b495588c2155222ec51908c219248e9845c894f0d041a3897688771c94324883f1082221c40d87530e9a0d044ce89ad1346103421d845888bb14d4392890f04da146423086492c0a3af42aa899d11620d1c41f884112ee221c40d874d1346103422e84590fde02cc25388751359243e17586630a3211841b886491046243c75e834d068e05a4455490f82d2239c29b8823132a58c42aa48238656208a46dc1f921850f661a38ebc85d70bac26d895e85d7)))) (q (q (ReplayFast.packedGroup 6 0xcd4b004f058292488498349cb8af615d43ae89cb0eb13c0e0bf818325d53bfe47c943a9de33bc42ad4ef788fe0e0a778c575003211fc9524eef867e0d044714eed86763b5a773c25728810b4e0bf818306b204ac37582d29da30d044ac49cb86be199a4acced1178d05960b280ff02ca231e07e895a8c8312142ad416582de05ac320816512b62694190816b118e23744fa923911c61e544ce87f91fba229a463ca61067e27c2320c02300220414320894f11464bf43c98795245a1fe4463894d25d215044ac48c7933a00944b8464182ca0c84a2187950ff2190435289bb1d1e2372320c56d0afe0594360914682cb1904463816502de26944e583210a52156c2a28f79148d272e2428a5282cb1374265832125f21e4c9168eed02ca120406d86991396563c97389791dce248a776c5290ab63f5c297854515024ba44c18a251d524b9c05989371dcf0d5caa948c782d6230429488c70a8a156c24084dd1165231e26588c69dc711cc2ad4edb8a52200423c862f29c1190632089610996256a320c52912b615142ad848109ba25420b2c5290af615b43a094d9090a11ec32041619f8a06040be8ecf1db63b8c4a7833b02c249543958f7112de14941c996210c1e025c0fe821511dd05867738edb1d9e3b8c4a78023002204141b089710e4a0d7448c833b063605fc0b0816512b603fc97e9121221e436c3c982a72add3b9e7678edb004600440828019025e228c08b910f01fe256a771cecf1db6008c7e281810032060c771831306a604bc451811722c13b8e0b48019004604bc45181171e953b6e07e802300223b3c08291289daf0c84a784ed1910a1ffcb1b4ecf8022008c0c1817d020e0a62766c57502fe15fc0c182c9059e0d6c37c4ec5922223bc34f89129d8303f44774ebf8a8e549a306c5370a86150471b44f78c3a13dc3af84f309fe201417c860c89ef0bd4180880509ee183275dc8e125953abe3798a0a9d4706b49624e9f848e23141204e9d8b0226542e084009d370d441958376925724ac0ac4e99867a3a4e12595bc9ba71e845d7c79525f927964f28792956707a4a194aa78c923af2551c89d0fed2a5691792e6951f19243614a8984964c1a542c5990fc129ee4d1875c94e3123409184be94db1bcc376858094cb05ac52bcd3d09b634aa525c34114875324910802486d30c741b448a583c2229251fc1e1251a22961209253114a0832518c31b1496009250dc0f52cb9282e2a5875893eb0d044f8c31713d71494a7849e5a45a4b9a4efc5470a521d744d1875e939f58d497349c986364c4497c4205840a082418949c38b7e59ac80849b38e8a13cc27d875d24aa1072051c1fb014526b619a93c92a0a20143128580934717244028603021d26763728806933701cc1de49958c06172c2c049898bee1c5a4bbc5f90cfd25ce2d2874892bf181404884188027004c918495580263c7a4a5c0132bd525060098fa2925f004c7aa492780264eb248fc0132afd245e009958091ff004ca0348fb80263bc247bc0131ebd20be009882e91cf004c7a243fb80260fea470c0131ddd235600994f88e03004c380441d80261072408c01310212316009901e856b004c15a487d802653da436c0131d9d21460098ec08dd3004c374484980265532422c0132a851f7e009955a8f6b004caa04773802653a22efc01327ad16be009932a8b5b004c98f442f802610ba087c013021d16060098580804f004c013458986561f7a283c54b0dc61d62280c06d27bd129616c92c4892f3eb47d384231d89124e956945c889701141d043ad910e0522184c31d060b3bb491942b991061ddcaa841ab91261ffc7ee41758026577493f4039800e00e47b68ec503fa3eb2085cde9196a53cc6e640e996462b84a798b1881a3016c3b940bfaaee1fe202cd5cd0ff100f629296208073001c01e80391ef900f60fc81f71dad00e60fd8ebe805b38a463786531cdd00160028039203a00b47fd8fc7039e0f5c7574005807240747e3805900263f1c0168ffb0072407401e80e90e621cbc39680bf206a17047d980050b0203444f640e98e26128482040d1893e1cbc39686f92cc22782002c5c1000e3e1c398859b0b2e17bc7f18005205102fe0098649034200e480e8731061e1cbc1828fb304860884491927f187901660e28f9e807b00e480e802d1ff63f1c0038f87038a073c7cf8eaf264600bcb354039805a3fec1bd8fc7000e3e1c0ba85010e5a141c2c483d500b240d401c9041097612843858dd71ba60eb416f864b0bb2341a01cc059206a00b47fd8fc7007202fc7cf802d1ff6016481a83d5000e3e1c2c4803c80730f542d880071f0e162438287110bbe40f4428884f255a4bfc01c93cb274e3d0c7b38f1301d20aec03787b5026a3e7c24f81c320223aba02cc02d1ff60f542d88fc70e5e1404396850700b23e7c2e680d110da0ae40e187110e063abc81e849f20224d5c42240d180261cbc398802d1ff601647cf931f07aa175c7e385010e56141c82084bb09421c2c6ea8dd30e2e1ad434c85a5195a370c7f18493092e49a412b82df1a0d01661ea80071f0e1624034805920823fac9ab936280b301a40038f8707aa16c42c485c92cb21c1474c81ab109e0a9497f8058807b3a4c7d9402d918a410428083050616141c0688fe3005a3d9c25f84a510fa3e7c16982ab1a0e) (q (ReplayFast.packedGroup 6 0xd4a21bd55112ad0d4e2fc867a859f244426f89008593145c41641f18e5a0d8492a413181fe231a086d5dd000204340988089132d04c616481f1021a04c4aee94dd0aea15b40bf81810112037407180d70bfe2784167824b1246091478182410cba25e41ae89ed0fa622ca167c17f02fa461c8d290c722f243b4045866f023a46a2164c1f1021a04c4aee94dd0aea15b40bf817d0112037406b85ff0592248c125918722f243b4115866f23510b260bf81810afe09143c5865d24b104c6aee808911e904360f88001021a139c488410d821a0b3c098816b09ce138c545413186320444aee801901ae05fc0c08023030604c4097878b05920b2c36286f71dde10dc1a984e70c7e2ab221bc4e711ad0b261ad82c9113e092c8d742c986720c64164824b06a725242a1892a85930b242738aac85930ce41a9410dabba035c06e82c9021a0b3e27389b8821b139c0bf82cf030205f44c6810d049610dc4a1811704820d7446b42c9abba035c06e817f0302060c36285790f160b2476686f706b2139c55688d7128618fe4f98a348af315d42bf86fb041605f427388d7131a045c21bd157229607dc85e4353abe63fba13ad371004907c6a6e85fd0bf25774000817f030205f406b81f1235e05d4120835d2c1605940b841f181ae038c06e80010af615b40bf801103021c3c0f88ecf0d660bd431f83a5048205d40be9179234646941ed88f483e300040b281710f0a54948d78175927e243412589b4821b46b48ab82ab230d0006086800105ea060c0be82e1053200440118106816b15b405a410d80020dcc000835303e20d4444f810d069e229c011801906aa238c097827511a215d42bf94dd02ea17e437d88d7086e1b2c879427586a60d3c453835502fe0dcc8c3857529ba455c8d582ab235a1c3ca5641f183e209d400041758af615fca6e80d702e909d61aa834f13260bd41b9816083e30434000835103e223ac1a783511236246439283530032008c097811704ea1e847f74275869e0d4448d8257063e0ce43ed87bf04ea0dcc8ab41f180020d3c0f885790db226340b7879b89ca261236cc023069e00641a9812f0afe0d542ba86fb06721b644b686cb022e0dcc8af46d98e4a095cabb957d122115e60f8879500020d3c36c81650f2a15e44b29443149915e63ca872500020ce450685792b5a256a2bcc5130af11b664a6944312fd07c60bf80010a86222c19c87a103e2056a21bc023002204142b6817f0afe05f400f821f2242464476086bb2c7a02c48bb81f7218907c60598339117a1d4a086c00106a20d3c1aa8353067204340f88913155e25bc46e898f1e2225120f8c1f100020d441a7835506721c8c3cd8537086e25c448a899312920c8c0ee82570f7e1e8497444378f36000421b834f06a2246c1a98019004604bc08b837322c110de0f8879b0a6e10dc3828001069e0d4c19c81730032008c3ea87512a221a142da86490c9a1fcc351812f1196225c41584d10db1232e0bf88cb23160aac8ad48cb82fe088408b9154917b192421d8223044243aa3f9c1f1086e25ac20f84e312a11f563cd81f100020d3c44887a70faa3f944a647d593b6222a3cdc1f10e4600041a8834f06aa0d4c19c889b1146238c453889f0a6a095c3cd87532aee222a3cdc653117907c621b816500020d441a7835506a60ce44838a971196261449c8f1112c9043634c8011003e000417a87450a5602c42888023021a0d441a7835506a60ce450681f112e2264c4a48a1914d20c7c12b81dd2932028408187931d6e1faa0f8c023002204340f888a3129a255c05087f32c4d07c6392831f03e222e446088a7113e526412b81dd0f3507c618f872503e224cc4bf89f703ba1f520f8c31f0e4a05f40f8891b12fa0774a4c80a102061e4ca4e90b483e30c7c392817d04ae3c444949443020602843c990b503e242da788c2570e4a55dc762c7a11fc92836000834f06aa0d4c48a88ef113623c4480890ba8861fce9548792886f1a64000834f06aa0d4c19c8f13086e1fcc48a88ef1222226c47889070d96527c7fa888c8fe73c4c0008355069e0d4419c87f312da2ab44c68943063e1c9412b81dd0fd61e4c7468a0d2c7a2a723f9c699086e0d441a7835506a6242c76285350fe613644ad47f3863e1a8449987f312fd3b164b886a114d1242e54b88cb130a24e4485896493cf235c34f88a292170c7c2a187f383ba1fca46dc6490cf9000600088db121615b42bf872b0d763c4c81e490b85ce000417e837691b7000417e890b00020bf439582e125311da614d87bb053102d62bf86b8800300440c080190306007c000832f0626000c05a860f0ed202c22eec56d0afe1afa000c8db0bba060400c818306ea000246dc5dd13ce236c48694dd065615b42bf85f90d763b148ef49e7830200640c1800180020c4a46dc5dd13ce03740be8f1111b64324788c17d03fa07ec8bd45dd9e22279c2b6817f030215fc0c1817d06260ddc17381d505c217740be8fb11f0a40ec0fc8ec49e271a74554896f0d42298234ecf1312b61a744b649e78006279c92a4f3f81920902796d17d234e07dc8654f1f89ca25b2789c69f0d4a296a4f3cf11065605bc7898a910112138c4f34f139e263c6e2929415128d3c4e044816f12a2138c4b24f1182fe05f41ba81d09e1f06040c1832d2c0257dc189463b8c76) (ReplayFast.packedGroup 6 0x286443289148df72a941a089c914a504c654e926d14a502d62ba857f016a1bec16b81308d774bf453041318d3a04c45308aaf0a3e28c205ac17306ca004401186f705d202d408388c700090d8e554896d29e6296a14fc3310df105ce35d88a7053e05ac2a388e31d7e149418d818102fa05cc53b88d712860cfcb0c893d0f4248b44b687950fee14341b380970496491448841738a4a1c8c18d857502fe05cc00c857f030605f400f944b11460d8c44a889f067a185c1b5962107261a6434d87f70ff21e5491c80f5006603dc15088c705ea226c3ae81f503fa026494480cf0dfe1fac8c090e70eda0a9412d436386363de474789370fee48b41b148a38a4a0c6c45188850e72279c19f8f7929e22582451c31b0ffe1e74747923901fa228a471c31b14e63de4468469d8d3a04c43e248cb918249b446b48c7830605f49d7429f853e29cc2658a52853f1aec2a38165118e0bd4198875d090a0044011817d0c7e578c08388cb05ca0a7a465c70f0d01231e0b282e51d9d229e53e831b1ef2229a459c2d71d45229e0b588dc91331a643fc8a1b053d1be60c1817d0ed11b3e1a0831b0a4a1b3a35dc6bb02ca0b9437c479b86821e6a3eac0ff14d11e6e18d818302fa149430b8f4d14611be635d86d382ca3b3c19880048d9f185ca008a308d770c6c0b986bb0f360d0437c8899155229dc29d89c913ea00941c986170fee162c443875329ea180436986cf1de51be63cd83410df2290c53e46f98f360d042bf85750df20c6c0bf818302fa1494525861714621a6434f80f512c20a8417a816b2b3d1e6e55786c1955a0c6c3cd87f91d1e1b023cdc87b294a29a235dc6bb1502264c51c87f7245a3b74360c16b11c51aee1a080250fee221c35d94c91306529c51246bb94ee20dc4c6463f8a8e20022eec7f7245a221c36c455f863a3a3a184c517063a3d84419427192b20bbca2041758a6e4ba2086c5171fb10016002810d000209c40ba89b90bba0b5c4c68a5b060b0cec4e44175800a1a64086800105ca0b7c0ba894f12ea563c4d241758002001408682e505be1c440b281710f0a05fc0be871503aa035c31f89c9021a0004172816502e20c140ba8900860b001408683050ada15fc16b82df0d750c16000810d000a1a6413883090636157c1728aa9060a263230bd35106d5157e002856d0afe1b02184c9b911e626ec17282df064a14944a789751d4a03f412b941684e3001434c810d000215b42bf870504e21aec16b83090abe26ec919897510f248b49748541133d157e18d833f06d61fdc3fc922d10f61a64919898f25d2150451d430986121f54456430986360c240b5855e8613237418488a68abf1e6c7ee87f910f648cc2728a9086c74b9c51242718c2e09c43958705000a043400081710bba0b5c148828b0986183c00192550046006409788c700020d8c1af855f139225fc4998901022e092c8ad455f9136230446580ff224d0d8e463817f06c60c6c1b587f70ff248b44438795112e1b642af4897a5fa29a236ccea927d6544230bc001112d09c6000816b0db204340b582710af20044011879b05ae041427289071272259412580fd224d09c651c87f90f2a4bf42728a4c800b09c400288b302d615e4483893904960dbc3fc879525fa29321a9c35902fe060c095900c800b139413888b3000a04340bf8173030605f44888899063205ac2bc8a8b1286146412581dd067a0d9c3fb87f90f2a21ec90e81512aa203d407d80f7013225b416b82a1131a0ccc55487231d723f643f586170c2607f4344835291d714aca5e48c7867e0cec45342438cba090a138c00104e222cc44d817111d6231c3fc48cb8496232a475c31906d60cf477788cb913e3afc46848c78f2a157e97e88c084e322cc002810d000209c448881710abe2aa42948319067e05fc0c0817d0e821d1417a833305d2231c1b3824b153a250c3c5824301ae19bc0ea48c78ff21e5497e8a5a8abf14943918319067e05fc00c802302fa53c474783932c4225b43fb81fb03fa07d416b91750fd604bc4c682a7229109c6459810d04e20b5c0088023030605f408382a1062a0b3e74787f70ff248b43ca92fd12fe4ba42a08a1c84e300040b888b3000a09c409884e709be0b3c4e980891d1e1fe43ca87f7245a0cfc438814b012e053c274851f13ee11ec2af815a9167001400089b9112f137c4d247f38456088c8c447d582d61b6627289ae86a7068c8ba4005821a00041728165000a0d4a2bcc17f03020d7479f4353935e136c4d24005800a04341728165000205c2138c317063223ba002c10d05ca059416f800511e223bc483833b0a323b5a002c00502eb043413882e502ca0b7c0bf817d02ea17e40ea80e301ae1a0431783530af218fe0bf818106720904610457986320dac43887f90f2a10da1a9c0110032008c00f94bb10e228020bac31902ea54944b28985152e52ec49c963704ae1c940ee930884e305fc00c802302fa56943c2820b0e2607c606b81d482eb0c64a928c2106d61fe43ca955112d50016011810d00220b940828145000205f419b81f1000a54940ba91c7224e45ec138896a800b0514000810d05ca0cdc0f881650af205fc0c0818302fa17e40ea808901c60014189833906ba0d4a2bcc965152227d454b435386320dac3fc879506a655444b743538af615d475c860f0cda))) (q (ReplayFast.packedGroup 6 0x1f7a1b9c0010f6905fe000877282fb00042ef411f800220ea087c001085d0196000810e805300042c040278002009a008c06526dd0016329811e80030044000800502fe05f47d9869d06e600a2451c5452511227e3718ef490bf12047eb418186da23e43fc4001830205f49d080008f131e2442f489b952a4b0a101c0a104063a321f2d1fb155648441f290a69133151440048978c92533244ac35d004521ce0c88ec290db19fc30186808c83151432040cd83322502065c0cd0196009c493937690b717e4021c1d70086074a02fc2c3057a0c4a004c05f011600223eac2632a311eae2c781f910b502f605e87aa8853186421447998b32165c3a046f9801e002c09a46d9828e1dcc17d46bb8a6a4ef2332c35703c209040db872b066a19943b9814728cd199619a872b06ae078417d92c9147d18ee74785dd86361fdc3fc922d0f2a486c2ecc13d029d081600382048af7147c45d457985fe21ca2bac54d14e110de196942082bb150c0ae4173860205ca21ac43512bd0dc617e837087ef0fdc9bd4201864a51fa0d1c31f040105de0bb81a2859f1b2c2ec42b986ae21b214fc317249d0a2e18b954884f70d14abe42438b2e55d20c1c00704f505ce18788e682cb152c536875c82c3152c197835502a329ec96e40afa8be1fda00fc3552a5d00660568fba800b00142bd857502fe06040c1817d02ca00441969601041a183c00180af003218c4011866506e60d3c00f80d3016b22f4885821f2341007e19681611235006600c832d2c02183c0c0817d041a025c7d0801e815f06040c1872d06aa0c4a00fc18102fa0cb41068097015a284c291801f029a03d4170828a803300644b78321030205f4196820d012e02b4509852302a2007e3cc8815030205f4196820d015a284c04b96010c1e007c0b78a90803f3ab451d4019830205f4196820d012e58043078fa0802300140c0817d00225804912833502e605f4b00833513760604912829f29e62692008c165000a06040be860f0486006417a8339041a025c008801f0c761aea008c18102fa083404b860f0c6218cc35c80108033183c00181810306008c00c801e80471cacab9401f815e0c54198829f003e0cf44f58aa0803f02d44a289390572251a00cc60f030205f43188633016a004400c894512723e844a38097110608343bb8331003d0066318818106360cf400c82cf0d720dac04b87f9248e1e5400fd551053d006619e860f072500460c080b500220064011801f142628047d08947012e220c3bb9247086d090e30780050486025c2bc8fa1137515e631889b48487183c002818102fa083419a833113763c6c4a741658bba00140bf818102fa059419686f91e8105962bc88ad02ca090c4dd4165915a06040c1872b066a5804307800306260d5c1af8975137e05c43e981651371090e0bf817d11f2222c3d086d9137e090c4da45dd800a05f40bf831b0faa0cfc2ee8e8f0fee1fe4916879511f22254167921b027a487244ac181030605f439583350c765804106860f012e000c35c831306be28623eac5790302060c0be87d50e560cd431d9601041a22e430780970a46000cb1296208fab0c6c0be857911ba23e43fc836b1dde090c468479b86be0c4a37cc0d304191b4e18d8efe8d9f0d041c945dd8bba3a3a360c31b1ef115b675482232a2102be2bd856d030205f410680af2c011aee50386b98a46588234ecf0f000115fe12b958a899f14d4a9d424382fe060412144c7866a3f7a24cc31b2cb5123e247949086c753fc3a843538ce209120b2c80b02c90c2628b836885a70c6c291814e859f02d4548429f82e6253a121c35f04850a2e0c1817d06620a620b9c0b5051605cc78f896482e70a2c05a829f02e62a4214fcf13063614641b1829f2b660bbca78429f86362984184861711820d0419d8a6912fe133c1a98a4685170c6c1458519053e29844b784c714fa227ca78429f853e136c4ad429fa9e6146476b833f067623044bf84d105a6291a145c0b5152225940b9d4f3149902d60b980b50516228c14f82cf02fe060c0be86cf0df2126417a82cb0dee1b0224cc17d0d9e1264478899310ca25f431f898a89330c6c19d8fdd1132185a0d2c35903490b3e451828b0d390a7e451828b0d3a228c05a829e851702d436941318a4e11ec2ad40b5826202d436281730d76059416c80110046041c24c869905161f143cd88a70fa904c60b981310d3a2252098c0b50d8a04c40b985450ada0044011857f030605f408386b92b6e0a82098c16b06363bbc1b587f90f2a225c05a816b0d8a0c6c1b587f7245a27242b6817f0022008c2bf818302fa041c35c88c105423fbc17a8fe9059d02d605a81731146226c09848a78a8a00640118963025e12fc26084f51de2272a44dc16506360044011810709321a641458617207e410419c9254893305940c1817d05420bd4a97849902c904c6451813106820cfc05a88cb0f0a1b02098c31b06d6185c3fc86990f2a48e407a869d118e04c4421831b06d61fe43ca87f7110e226c31f8a1d112e14fca7a48a382e6225644a889f867e0d0419d88dd155e0d4c4c748959392298235dc31b02ca0b644c7833b0d760daa37dd5150ab51aee3fc87950d7502d605a82e502c9126629285450636004401186fb1002041c4638895068228c430b8499113727dc4328900912b) (q (ReplayFast.packedGroup 6 0x26c449d837b10520de21bdc45b06f62a4c3a2852b14061d0c22d837b1526183c10189090e6e2a1a1bcc45b149e040c976898714160dec54986992b1e259c1b98659150d040e22d86f7130e1b8c54686f306f62a4c1bc837d149e147c25689591196040c4b3833325a60dcc46089090e8614ac192860f14060284216938f1031040e28f832104ae1a8408187790939256e12b95b292b3116c414c655150d12b622d854b25ba26c452786f7060a261a1c3c65509ed0dee22d895908b628ac1bd83610a9e2a3425686490eba54bc3628386895b4bbc1bd4387895a29ba1bdc45b119a28ac22d837b13620ca4292872306fe0df42a0838686f71494399872308b60dfc1bd837d12b62a3400f8a6f12be233429e882710521fbc3c987750f4228ac2868edd25ce025c4c3893b27221b9416e86bd026e10dc23684ff0c92242422c8e8d08c2280c222933b0891257e22d895b151a007c53792ef0f0a19243628a2b095b1494391837f06f60df429c8829095a1dd40888f8908bd12b6292872306fe0dec1be84ac893b0de41bf81030939256e22d895989be293a4abc1691199237e1bf837d0e4a237a4a8c54d0bbe059a4a7c1e503c6524243ec5f70e3e21f4972494d89b6269a4a5c4db09a229224a4c4db09ca29724a2c4db09a229ac00f8a4892874b7c4ff4937ab22261a499c0e10cfd249e29f8a2a924b1964757491986c21bdc7fe48e58cb2141a469c0c50182009a464c54f02a11e064cc89dd138e58f44f4445b82de116c3c0899909ba269a45ad51108a63aa2450c13d20a5118e09e9238884f109c3a3445b88c61e044ea845b0e0a249a231c4e708b7116c450878113c624cc2a28463153d228645088c91f9622d2464c45b124922d6472816b08b61e044928919116a134c464864111a524963c08527138e13744fc491991423c8c450845b0f02246449b8943128a24944ee49458c5e18d476d96232c91250e53f84d313d124de2a18525126d24fe33e89358d561ba2492c4d314e924664e384d313f9228622d847b090a2822231c801141d116e22d878113ba137452a445b82d624642a395271142118c26e8935143e116c46144638f02275445a89cd124a279497e445b88c6116a49cc5231dad24de18e837d06fe1c941c3493389a6139c53c492987420e7c005941a923305ac472872506822464461854306fe0df42918827123e1e4c09e82d2924f137426f89e292331e0449385431231249e26e88b492330c6c28d872506fe0df448ac8270f264be2472ca6b0f0213744f748a1867a0cfc45048df8a86209a46cc39f2bb216943a048a986364f54752445b8176116a42fc9152c2d1ea61af88b88f03217c3d4878102d623941a0891890bf12043d4878102d63f5c46f885f11b22674454833b1233272446149178ff2009214fc11b053d24565d787f8915f09747ff485fa4da230a3d4c16f0f0205ac457478190be1ea43c084811fae245a42fc78110be245222dc37b06fa150422d815a922b0cfc3d489c914d520863ff80248f5312043d4851f104227e43c085290ab6151452484d514ba29542fb862f0d011ea60b787810a52156c2a28543069a1c941bf837d09e21ea448a87c114912456392837f06fa150c27887a9104e1e4c1a685290ab615143e0891490431e0424085290ab615140b788210a861c941bf837d1356009429195229043150c1a687250232148c48f478189021e0448c88210e460dfc1be8927149214744218793104e150451349278e460dfc1be853d0232132c535852509aa209c48f8a5d0f260d144ce8928904324643c0872306fe0df42a189270232292428e8820924f1e043918543069a149448f49198a8a156c28884f50f0224644938541143e137c51b49278e460dfc1be882709e21e4c3d492e912524bb44938a6b247204f47f749278e460dfc1be8821904e208248cc5450f021c8c1bf837d124e246441384f10f261ea497489290dd612fc0888fef108629aa494c8431301249e2a287810e46007ca9786e3067212fc088891f0a8226844e48a1e923f0dfc1be84f10f5205623c0c37f123e29fc2a284810ab6149c5318a1501fe05bc4de82d30f261e749168a3d0a821e04974872513224bb455849238a861d5248fc16f137a58646e98a629237149c7714387904e0e1a48cc5410a86290248bc16f1381245697e89aa92270cac990491189ca35e2486ce551d0253cc6744907a45a221c2b649018dd23e9247fc1e104d211b406986e10db61dcc10948fb831a405a47bc32d295123d67529033246923ce18b80fd2622052a478c07310ed23be5e18b8329e62f2a352d56919ca39443528e7c91cf19d493244d996d213645a648e38ca63af20a8c355065e14ac0a848e18192091246ec16b1649235e07e80ff1955032e342870927fd000600080ca8ccb000433246d980021b620a8c00102a10586000816082cb00040b248d580023aea468c0011329232e0008a6c918f000474e48c18002268a45dc001135922e600089de9163000445847ed80021fb2009c001002522b6000894a914f0004493487d8002247a428c001122d212600088fe908b000447d483b800223da1fdc00107f5204600088e08fbf000446a441d800210723dac00110211dce000887c8573000415c46e98002214234ec0010dd1177e00088488b030004422442f8002) (ReplayFast.packedGroup 6 0xa24c6c87b13192aae3f880d508c21b143c64a9d808a0e9a4c6d4c513191bc63789558952f2a5c33349b58caa2a7221dc9b522c102d605a843a9553138c2728c3e954b14cca5f4aa18bde00a254fc371065a3be41bb4a9d86aa059254cc4e509b637fa54bc1e51ee52a569748c1e849319a47c58248952754fc3a14a9189ca3852037c06f25252a362cb945495170ed42e184c0950f13cc9ae4a81860e03cc2d74a7f8c92500a53ec18d116e491a53dc1e3012929e6378802894ef06ec25e4a71a52e29c203dc3b700f529d61098a530c7929ce09287d494e3595c50ac1d7142a0742537c1d51ea24a52536cb4910662d2a425c54b10964a14ab343ab89ea13cc1d54401880210240229460871b0e348444a6ba87212ea534c56527f91ef63de87a08f67136c6e34147828e1eca531d48f042129860c68f63248d297694293350981296e33f886d0cd922f645e8ebc94ab13d431c94b50975294e10985a30419293e97a94528c4f099c3134a4d8a2e14546274a4984ae03f413b48fb85ca23ea21cc40d017610e2523c4e51b49290e05d8a009483136c6c14a3f808a102251ec54b2a4d28ee33f867d0bca1dca51bc54b0c4a18dc41788cb25a128d69a692f0945f07947e64a2b89ca385a513c34106762c02512c02518a1287e1a0833d18bd287607f8e029437152c9c84a0b941648fc25d4a19a88e08424e9c33509ea122c3a289d3100928562ce85fe912b078444a4a138b22011406f4a0f89b62c62506c147272928262458626940f136c5a34a038812100c2cd83a68f371cb40f0879a940314dcae549fd905e1c024fcc4db18cd03ae3ae875f01d6568a096c12d024a009a4fbc18d244927be1b086210c5a05924f6c5af042522be16c88ae8c7313d4a0e46278c72189c01449eb8e2e0a4438f4281800e0a024f4c0952a72105c25649e786820d2c60849e389c6136c6e649e1a2c204fc84449dfa2d204fc85349dda39e42241e691d4892b3c2424a49d5a52e51ac93349d38c6e1afa4e6c4e509b6397a4dfc513137d272e27284db1c41271e131802293830c74b0449bf8a2a380a4dec65d1ead26eeaa88cde9373204423649b5827644a24d8c4db1c9926be26d8e46935b57149cc8e64935703f47e849a793922f72077c0ef048126969118148920318c439b95050d56240227bc65d09ee549c279846d0dc21b6c3e185812945268ea82841c8f871074b1d41ff8f860c5c19e81dd03fe55da4d0d50525de26643c2499faa0a22ec9e488450dc258ea4ccc6db1089265e078938c932b18dc31280289113222432e835f0bf23b943ad86db0ee5264e1ab9506857f0afc34a93c4911b408c44649918732111a3a6c33d0e99262e29b898a8edb1db42b1498f8a2e155493e8746931b1e54913498b8a662cda4c3d0a107aa42aa4c2c57b1c95260e29f93bc9303162c434c6a910d220aa4bfc72f259125f63248ef692f30d0419f8b56906320c441541039c9a052470d4009820600220bbc10302ed0b3e08182ce8ee3040c3b845638206158a415c10310551db6081876c92eb078c453497188fe3f2a4b7c96516a525b62a0895892d748b43b2496798de4b9c714496598e24b9c7154961865a534a4afc0fd01fe333a4aec47f13b125661a2811712af03fcb2249538a4e11cc7e5494d8802173c783473590f61a6439a474d867630622ddc64f0e9a16ec22c494b89ca38aa4a4c64907b12516aa88cdc9277097442649379d4a323a493c5411c4d247e63888331811245e370856084371e843d187bf0fce086a45cc335117123ee2fc88fb0e3d080e30c8202922b103497380bb0ca64a72484d57b25d11da6198818d04ba1da209ac18d11f103be077813491bf194c9de48c386820c640a4824b244504d603a813484a71724395937f1f16094c394825d27c9206623286532c091fc606a85f70d024c2c33f85c90ee506ae18e81ab29411e060f08357101a406c793837103721dca3b2c5250f2621e452f894686f71e8444588611fde1b14088838482070dec4a4810286ff173c40c437d812e58821bdc37f06fa0dec53543838f2620fc43c850d0eca15521bfc38312c60dfa278c8d10975116e19a84ab073e57642d287428707116c0b8837d020625144a4437f9296040a1bec1031292040c28c84db09e21e7475288df06fa0d341a388c3129625744c0812b0dd60e121bec10309b6295448a837f06fa040caa5888b0a6a1d4436285190e4a138c46f83650fe2220c484869924660e0c3c049158206138c26d891513aa0e0e1bf837d0206552c44585350ea6192428c88410aaa11841c14915820614d428c837f06fa552c420855508ca28ba484c1030a32138c278879d1d4a237c38d871705c617dc4a948df82062534081837f06fa552c48b48cd8bda1a02414c6292c8d13c6081851906fe0df4392853509e1206694483c300e6082a35ec6e5272213f43bc81370d7a196432a8581294600a23bcc2651d2912b637386dd00510dee26d810388b6040c54c8a4f124e0dea24ec1e7114d0dee22d837b13620c6c0818a990e4a0dfc1be851f122910b616a8e9a86f7116c527845b0a3e040c54c872506f61e4c26f8a8d02d223342a1834d1086247c5498117126d0dee22d81031532237c4ab410388b6293c08184cb14dd0de624586968207040c2a5845b0eba282c17a835506be)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1cac13f424984922a5c0c6944e8507152c1aa875d0dda058427d92dd0b92007c197872b090609fe124937f0ace182cb2386bf06260a0c142827f0b113ade4da858111993ad60b4809a9493138cafd45dd8a321772467c515119d0a4e1908a4885030a4c1404913869e244a473c59711cd289e19f8a269d5f0cd494047798dbe1de2542c1e10f151c3e3878a8491670d5c45946178636185a463c603118d24ae19f892a9d5b13945974c8bac6e32cc4ff8c8a94cb0cf419f8ad691bf0cec532409b81363ab4308409b9d5a026c46f84672bf53ab604d846911be119426d8db49c2f11946dec4e51b79316e26d8b28988f136c6fe49bfabfe10144df4697870e1a5a50fc649277918ee232851509ca38fc18e863a93f7136c70f48df91be4fe234bc33316f60dcc27a87430c521604465869691bf287c4fd8c5b0c22258c18d84db188e136c29988df1c05358618d93bc98b7287c54c4c5389ca486250fcd61013627ec629846512c6287c18d8c5b1d66516262dc963143e27247114c539ac2026c4fd84651c2e0cf462d8c5d24da314a70bc31b08ca27241b58e231d661fe26fac31b1d660cf4a2c4d619bea026c4fd846512c6287c28a8d610bee290c76b8ea2999b3b5c6664df5813637ae23289ca9ac3316419e89c91c3d313e6278d6108ce353a627c46908ca3542113c3491fca045c12b87a10f461b0c3df87e7044d309607e9644981f119448842598c261efc117825902ed2ebe0bb8b7d845e114c1164b7b86660dcc3a24a4d88ca3852521c6b325661ca438b86e70b0128962328d7693f7026c70a84651c5527be9738e40938355ac97448e98bee560a2d5c18d05ca16aa40dd2ed1a1d077e19e81de90334b4c465409b81364fe23ebc34914851f5660088651c2d1d8626d8d868eaf441c8ce821f23811a1e12f80a9020d16ee07f84988ac70cec438409b8eae158c04d85bb0d0e31446278a4d068214d42aa84e5108e31343ff963713fe30144578c148d0f0cf43438df71bea270429a8517049615542728bc11082211c6f9887b0ffe561c7ec96370c1e1a642dc8cb68d0f14cc34387610aaa145c5e588c31c311d8641f8847110e1ffc0a48a8917991a1e299833d0a32155441f8841108e221c3ff81492c6e386409a8cbe8b77026c2dd861589b6311a2ddc09b0eae158c2dd861512c62aba30ac5330d0e145c18e84e50c291a1e299833d17960c6412595c725c1185619e92e10496258c5e445bb81361d5c2b185bb0a66184626d8dea8b77146419e8555108e1ffcb1b8f77156232f40c689ef1c21077e12586190611026e2b18757093e1d8404d81df144a145429988cf108221ec3ca883f1036221c2068e8d243a4bf45be8b7b11d203dcb0295d12a9616ecac3864b0d161f5c5d741df83be3a6412dc4db179d077e19e831b0a2a14cc40c92e10496198a04dc7610a2a27ec61285150a66233c42387ff108221ec3ca883f081a07bc24f831b243a580c97e8ea501ea03dc04d8ead0e46561c7ec89ff104e184434387d703be096c3f580251842303c09588750faa031430a4ead804a321a4fdc9fb067a145418d8ed71d5a23e42aa8535199a1ae41c980970c1e3f02756ce430a6a58fa6b6c331131928965b98a1d90ca3172471cbd710ca38fa3b0c76111c5247626d8c5291c7258c4e547618a2a14cc467883f10361d8442387ff10821e544fd891c8eaf1d5c2b188e3143a311429985190aaa211c3ff8a24943b0cf428c8d6d0a3214cc2aa883f1082221c3ca8149143a4872471c5150eae158c4718a1f1ad93a8e26d8cc09adb35b429a89c91c4935b618d963e984b317c5b6c53502721552471c5150eae158c29988cf1082211c3ca87ff11c627ee28a8533119e211c3ff89fa91c7009497e8c6a8eaf238c4b18aaf11c6258c2b18757183e139474c8bd68eaf238c3ab8b6c983f139462d4b6d92c62a962728e3891f3211c18d8eea91c7238c1b0896311f20e1c97692ef02ca01c431486b705d24764071867303ad27b62728c4c91f3139470742158f0a1bb437992ef06c2258c0a2833515621d5c4ca87430492182ca278f9905060852471c5150a66233c41f881b0ec2211c3ff88410f2a158c47c88e31d1a28e45b648e38ac6145429988cf107e206c3b08071108e1ffc420879506c2258c471838725de059432486290d6e2a94174836f043e464a471c56312c6238a48eca3925fa305a47cc56312c614cc28a88cf0eae21043ca88e389ca4bf472b475795620d841c389ef0e6e169c0b245638ac6385230ac87b128e183c47c817f066206644f64563ab92307c30a85331ada127c612891d1862103439189631866233c26d883f1082221c40d88270f2a21ec2dd92392466251c07b86870b1618443eb85628c2b572460f8e2b0e0a35b424f84db12c6238c391840d0a66233c41f88410f2a21ec4a3923324723a9441386150d0e03dc3ab48e391c6369a74ecd7b24da35c2558c3610152029406989508ec315343b088750c922ac260fcc1f1c57136c6b14dd389b6309a60fd5c91482307c6e98e1589b635c26e9c4db174658cc75a8c3f890617dc3078680983f18c44ec96328d6f0ccc35b874291c70d2c4714c118c5212b24ecc48313b12a2618c8a8893df27bc1084baf8c2a158a558c0b31549089e11382ac9383145c4e04aaf89ca37ca556d2b30d6a) (ReplayFast.packedGroup 6 0x45c27186c30b6a36a230ac8bd10461e4caa88cb689c3032c30a84e10136032c373851902d21dcc00f8e19179a18c43f8c9d913c51dce04d80cb09c21b9c3f88a2b0a964b7432c89b50ee617b46de8ab88bdb154c23084670d0217b46d747738ad218a43b98bca8fe337dc5e087d98a96277c96e46e782d218442028c5a89c3032c04d84e116e21b9c39acc51003e27b2373c9ed12c205a460a8acd0d47045c27186c3186a16d6324841e89c3026c06583b509c2007c6fb8bcd0a6625840b48d1716664ba427187a11b6621ec2c4d4c513b1138604d8169076a026c06584e1090616245998ab90a964b744da862d1199162624183b50136032c55792e714561e842a592dd136a21ec2f694c50d01138628b8a6b0aa613842338dae89c337cc2708da88aa714dc1a48a010aaa02ec41f8df7245a4ba440d43b5813605a41a585350e96145c06583b50aa617dc20f848313b2296c324860f0dce1d4c38b87351115154e1a58553164e2c5432984671d79154e20284e31b510ed67568405155d09fe16e80d481970ed413f80cb0b1211944328e3a81970ed42c4846504fe2874065809b076a07bc2c4846508d2118413f8553003e20c46e0455390ca16d2065c74b01360ed40f7858908ca11a4230827f019621944188dbe8197119406585b4876b1624232855318b2154c2c4809b076a119462f801f183d0ed604d85530b121194234827f18ba2dcc3ec81690d462b3a1d5c3b507551f662328c1e8aa71624232809b0aa61fc400f8e3d0fe2154c2c4846504fe026c71d81690fb2119459d8eb3003e19a41a585350f423f940ad89ef02b11fc62a98a3f0b11154e2c4827f0136154c519846508d2118400f8dc117b60b9c3f84a33813609fc2c4846908ca154c0b48a331b7e2f6459f841f12c2192480a8d2294670d2c04d827f0b12154c29a809b003e1624232846908c209fc51986a3162e3acc53f841e94672ec4418c5f713b2065c52d46a3803e11844b086a30bee107c4ec8a5b0c9221441da95f90d851a8e6818eb31d89154e23285530b6b139471f4553819605a4272855308ca3acc3d08e41167a4ba49768d20819705a42728465152a0d2c29a84651d66222c3d087510ea63fbc9748d2114661b142da864d022204f41c287c519921a8c342883101951e362728b668eaf139426d8be28b131e342c48757013605a456b481f903e233a4a4c4db09ca319a3c6c09b0f1a007c2c4875702d22522553c5330a6a2d024a4c51516ca0d2c75e865316751e362c48757013605a42728b608b1316243c685150a6e1554420883f245a1d5c4a492e91839252604d801f0f2a0d3c16e89492aa230324a4c25d1f5232022c4c75702aa16223c6c5150a6e155441f922d0eae1e3404d834925ce28040ac8949003e19a497489ef827e347c16e808920e6088c84349498a2a14dc2aa883f245a4b9c4e547578f1a09fc04d8757154e25244f7801f155127be3ab816913dd25263ab84830a2a14d42aa884110f605a456d89ef0e8e17dc55a867f12922b22553c09b04fe1e343ab84830a2a321400f8aa702d22a5a642c09b04fe1e343ab81692b9d2a562728b3c93bf36f44da47578a2a14dc2aa883f1082221c43d875713be007c4ec841f0c1e1924a888947190d277e3ab85150a6e155441f922d13be32149768a94990b139464249df8a2a14dc2aa883f110e48b47f7886102221b144ef84c0952b14dc2728a9493bf20fc443922d1fde0444a888649090619fc1fc89de8eaf145429b8555107e48b4241834925ce280405989cb003e17dc52d87570b9a107a3c6c78d0f652ad60b4896115692636171898c917b0d3c16e94d305ee3ea23c6c09b2baa145400f878d117a05a4592c4e3164922f600f878d06963af4329816909c62c5a3c6c349140202ec3c684e31b811e3629a834b0f1a155450086c5107e02cc91688bd1fde4a5cafc4de78c5a3c626dec62d032217bc608c21115bb03843404aa982d22b72535c4e509c62c823f9c1d925621252141c2830fe643bc11090e8941f020c072427f81363adc554827f08c217e4173868110da304438f48c789c6283a13fc51504fe231c04d8aa913c614d42aa88410f2a20fc91687b306963af432986490f1a1b1475b832f02d2534c6de8153258e13d42798a6b0c7136f67668fe509b63462554c8c7155211a470b4aa9918e09fc6f38aa90a2a0d2c75e865309c636f2766ce8d15753ade46385ae8f67138c82f45af89c61eca0cec17f132a084c10881e50b5e06740144deb9d1a2e7a53bca7709752b6626d8e5a954f0d2c5538c7c93df139456c48c784fe27bc6f588c708ca27ea6f5cdeb13dd3ad62728e40947f119455249ef84fe026c4f78eb5118e3adcac885150a6a155441f922d147e136c5688fe5182d28fe29a8555107e221c0a489fa918f17dc24189d9083e18a49ad88c711a228fc1d34eb78a2a3aec75b8ec189b631aa75dc4db1c493ade2998555107e48b49738a9789b62d324f7c27f013614540b48a970906470426d84e5243e155441f922d13de319c4438149120e2cf24f7cc8513de2da263ec5fb0cfd2a5e0b4858989ca145490f8555107e48b45b08e3925ce31f2142c533119d0a0e8df919b043e441213fc09b003e575404d854b06aa1d7437692dd0b920a0c75b854b06aa1d74376816109f64b742e4801f065e)) (q (ReplayFast.packedGroup 6 0xd740f0817f0482039404481bf076a1b4c681426d8a2a1d84136891109ca1f5474449118a2a14d454d426d84da215e2728c0084db14d42aa84e5108e2ffc1368b9c8ec305a4064835d03c24a340bf865b248e0ba48ec90f5219a120c07186730ce24a9484491db23ba215c8ea463b84c6026c0b4863b10ca1d8231dc0c902d221d4607863b09ca2eaa31dc0c906ba145494689110c9214cc467863b10820f643cf448b89163a5250ec65b27692806561861916c527f61ab932093df09144efc0db0cfd27061a08b68931f030c063802691b706b49e6878a90630b7c0d68089292920669de860f11b5115e22b91d484c7098c9fc47cb8f961e4a2eec31b0bba3a3a3cfc7951b4e3a9492d8331194d1d261af854b2a3e197c0b2875d0dda198419a899510e51cd619a835f03c23e3439a84fb00060bec30780a9244a1d24380819b0d5e211239ac35f03c228dca0c92250152066c4fe463b89ca33f22ecc5370a2a233c2aa863b1221136641f8841245a1e549748ea51d1a2dfa221cea51d1a2e32131c2630bb2026c26c8443140d1b9e3ca88188887007c22183510a2a3a1cac883fd0dcd110e29b801f06a2145439a959107fa1e7c916950b25d2078422188cf1a3d1e7e28a87931d4a1dce26d8cd28e6b14dc1a88735245a542c97483071382351a39ac5150f263a9424d8cec89b3098c00f85d901361364553849b003e145439a89012b2220643c98795110e21043a5473595de55443ca8841119e2cfa26cc2630bb2026c26c85370936007c28a8735120256444c7879309b648b49748d308e6b14dc00f8cf12aa21e4c91692e91a9a138c0658de889b3098c04d85d906a2012424d8351085a0be4a5444439082576c3b9442d8a6e0d4428a950b0f2620fc75288cf19950e161979421098e3abc31881cb15b9098eae784d90bb2026c1c28263085a13942218e8d0ead10b697684e51d09098e04d8263085a139428a84431d4a1cd408b92190f3d1cd66a587351929110e29b8793245a4ba46a2442d8136098c28a84e52432110c6a4426383c20cb41a88515085a1e349768665018e1b64011825504c605fc10681852ac233ba3c6c4e51d050e1629b83510a2a1e3441f8841245a221ca85879525d23fbc43081e11d4a3a3408886c517120e145cd478d8a6e233c55244d9813628f42ec883109b214d43c689df10821e54746962c93bf233c54a48199d4a3a3455b478d8a6a0d4428a81e1103220fc42088870f2a3a944ef89ef1d361e3431892e293df2b7ca4f8aec93bf26fc2168aee9063026c51e85d90a2a14dc41889df140220fc420922d0f2a4ba44f78dea9403233c75a49ef9046263a4efc09b0bb228f4418853706a227bc916950b13be4ba417c8a01119e13946904a018a2a21043ca8ea51d1a2dfc4fbc2e1284127be29b8793107e3a3446789ed89ca2f5a4efc09b147a20c429b945f05aa206428a88410f2a3a9474684e5171520c629b83510a2a078440c883f2a1621043ca8ea5107e48b497481e113be3534418863113ed277e4df842d19e126fe33280d31d5d206646789ca8bb320642ec809b10ca26fc56189bf003e277c29a8b6493bf0cb492d8841137e233c59d49bf8652219400f83510a6e26fc5fe83832a160aa41838b9b13830b747d44383865214541c149bf8a6e007c196925b28ae21044678e3c931f3a947468b8e9097045c1a28c24906320fc420922d0f2a4ba47528c969033176440c809a90372a3c20f48198936007c43286a310322b1c55b85352aa21e5442088cf15752066432849b003e145429b87730aaa233c2718eb30f424ba45c980cb17611dce41f8841245a1e549748ea5171e22f45bf46a3865a258492d888b0f422104351874b954e233c2718b4115ea2c5c1a394fd083d1a8e29b945725d2233c69245d981361764272874b0a2a0cb490f92190d4615523a5c86517f1176604d8a3d09ca1ccc04d874b0faa238c29a851508ca233c4c7883f10822b149168795065217647f7474ba43e0cb435188cf1c82515c59e46a3a4b621020b0c54b06aa1d7437986ed02c213d496e92ed136a160441485a70b321a8c34047358a960d543ae86f30dda058427d8819132a079454f42498a960d543ae86f30dda4b7400f832f132a0924b2346e78a6e136c69889c119b11a8e071884b03a9185607e81112c89184604181d4859b044408b8d15069e1bac1664553865e18c402483010426038499443b588d211946df427f9d4a2e0a0bbc61302ed032e375827e8137032c04d85530e6a154c1da80cb0136184428885171c22058470946118aa60ed4065809b0c22007c70946118136032c1da861102d23ab2308c3490c2202ec6298a008aa70ed40658553189517b64a395510c1e276465444e185ba534c375871b062a3e0a1dac0cb01360ed4622873502d22b343a584e5189a26fc27043b58136032c2a983b5003e136c70143b5813614640b4809b01960ed42a98aaf1456152c96e89b51d5a17b43148a908aa7026c06586e6876b032c04d83b50e6a145c4f684e102d22b32270c4e10d463052270c8bd10461e4c7528c04876b1384193809b01960ed430a801f0aa605a45994553803e37dc28b92e70aa61e84233887b1b6630fc39d4615813605a41da84e1064e026c0658aaf1456152c96e89b51d5a145c97393870bd916d659386151a1e) (q (ReplayFast.packedGroup 6 0x13843cfc79f25ce0d3a42bc85710b7026caf848579046215a3a5c4d10a2a1d2c267c795099e35ca42bc2630136215c2a781692722570242bc4d110ae262c467894b12c235ca42bc51510821e543a5832d29a6206e27289ba8f3f3a94661474b9d4a3272231c319062e2e3a131c2630136118a39ac30705f20a72373ca39172d1a8e4678e288c7725d4765426384c6026c2688535004a1ff440b85ed919e136c70d45038f2a0974198818d05ae140c14c45b589ca337a24ec2df035a216c000878b093a4e6a2bece8d16e9138660c92e915a5098e131809b08d113662688d8c88d313444d7442d9cda21945f4434f9d4a2b9a154c74717d6546c5c242638136098c15495f102d215f426889b12c3e10b4ac8834e885b587c24d8515085a13342aa846909c216d4445874a899b210426c86e6885b587c24d851529a6133417c88cf085a21945e8457d8936078448086a309a210b673a842d16a909fe79386e884c70aa404d84d104c605a426d8d7e84c7587c131827f08c713444d8427f89a209fc1a7c34f0707136c5a1434f8a2a0d3c26d85551a4e11a408b881b1b850d3e41f8841245a1e547f28ea51d1a323c7ea8b9684ff1544ac8817084c7587c1a7826309a2587c69d8e7504fe2d5a131c4d11b262584131434f89a20d3c2318b091b2233dc954838288c7145427184630aaa15f45aa8af915a62c6c1c18343112e107a2bec34d0b6a1e54759857d1d1a2fb22dac88b0f4254449748649083e341a2bec5150f2a3acc7528ce11baa0b8c555446390821e547528e8d0afa21043ca883f245a4ba47f784631a7115f655f832d16aa2634573434f8a2a1544266855502e20d3c16e896107fa138444585630d8a21843a8834b15a5158e2fc871e89c31e547598442899b20fc42087951d4a3a342668d91174a327416c8d6c899b258445e8abe8553026cae2427fa5d248b41c142639cea21945f741398fee1d949c940cb867e3c5204dc27f013613344de826301960aa40648875027235bc68b833b1392380a09cc5191c560c6c1a0853506ba032409c855508c24ef4b108649012e551c0728951010a2922166c8df06d50aa69fc80cb819609fe1318c46819705a404d8a3d04c60aa42668519093632fc7528793245a09fc599853725d2345c0658db308ce37da154c1690136133413f84e109360d4413185b50552012416642a998b6119c26d83291a220aa43c988790bd9138626685190136126c13f82632b220b342da846709c2032c58a44e1917a21e427044cd84c62a62166cb31059a32f450b8fee84ff09fc04d82630a32126c51e8169099a2ccc65f85370af9133629a8555107e21049168795099a22f49749551191913367528ae284ff146404d826302d228f451584cd0a6a155441f8841245a1e5413f8ead0ac64ba402b8d1084ff098c04d8a3d02d228ac29a855510821e54266882304fe3a9402b8cb8899b14d41a881e1070a133441f950b1d59158e2728bc8899b155428b8a9084db1b149394263899a09b4131809b01921f3c43a816908ca1cb428a8d1f144a0c6c19d8fdd1dae21c43fc8cc717aa3acc39a8e3a899b09b413189630ac6098c04d84cd0c76215c272879f1c71215e064887509ca2f5c5ce853314a2233a31dc26304da026c064816910ea0d740f08ab129de197c92382e902ca4764546819101c607622b1c63b0ac51e7e299897b119d18ee131896304d9158e13184cd02d213946ce44cd84da098c3e7809a876b04ac2b5419383260762136c2630136032443a826d076a133446f887109b62f82266c35d01924da4094812310ea14540f0928d02fe0904324924707b2238c26643d98b9a4da4091812907b11336064887503c20d749b48123025205fc9238241034204443cf43b584da098c0b48a2504c609b40b48da10136098c13683b50a2a14d42aa88410f2a3a340b48ba8876b0d7406493690252048c0b481e1251a05fc3249247076a118423480e5011235621dac8750a2a0ed448843d9866a49840ce426d84c6026c1ae80c926d204a4091811102d221d4136863b07b21334232856310ae2f6a2b1c34110e227245e744cd87b2026c13180c910ea05a41ae93690222048c094826d0c7613344a1856309b634c24a1cb9f060a2f92266c1110a2a14d41a096050aaa192441f8841108e23843f187950ffe06844b484cd128525a61a082ad05da53024a1d2fd17290f661318169149a026c13180c910ea05a41ae93690222048c094826d0c760f64488c4db1b110f660b480c910ea145429a855510821e545c883d90c92107cb19463b81920d7428a81e112024a340bf82410c920684923863b0f3e238e29a83412c0a1d4c2308469112603943ff808919151e7e28a879f06760a2c6668cf10a66250c467479f9a4a325c2998969119d18ee0f092470a2a18ec1da8461189e1d8604480e48c7714543cf8d7d099f210414243b58a6a0f642aa8969191109b6131809b06ba03249b48129024621d413683b5099e18ec23289ed0ec2215e2b18d248ec30d04438463b8a2a18ec3b084e51a9602843eac33b2c411d8618c85150a6a590231dcb6d10ad133e04d826306ba03249b48123025209b41da81690a2a303c2728a47099e577a1dac17f1d5d09b6131809b06ba03249b48129024621d431d826d08ca0ed427288e2876b119423484610192) (ReplayFast.packedGroup 6 0x272472741a386760c641b381a30ff10ed61da8e07122e15bc73b87b911fe2d623dccbf1122e38c42a083191ef20cfc73186f71d1e24ac3fb8111245a1ee4456491798ea2fc454487f911ab1e5402b8e4e909311dc3b047c386663da2380c4d309aa376a13bc4d519b5068e07e8257034507fe2a194ae83e71e54b13814b09da07fa0d1c7db0f2a053c0a5827304ee13b40fe81f30345198629e89268adf0d7c31a856f10920bdc3308845156600a2330c6ab25ad15be2b786610f85181e69f8edd1cc915ae5a784cb16890ed65f883191d1a1e543fc83b51fba34f21dac60717e215ac74687950ff22a2463a8831076a37642698e628ad72fc474687950ff21e4c916836516b20cfc3e08e6311aa39ec3808fe51fde34f4088856a91ab54c45448c7489df1fdc27795d28c0f181c69e833b11a9236e5cc833b11b5233e56a89fd15d1181e467836517e239dc5ac860711ff032443a88e389aa398a46fc4d517cd236e4e48bde91ab21c45f848cf86ca501245ecd331ef6389a456c35711b5225e267813715d11bd64f28d1c8d2f0bfc130c30704c23a7a31dcd430f9e2bea057c0af06d50a9e20682a68bdb249434b4137870e18ec09b86f50bd920be63a84051c611c063038bf083370cd40f0820f24a60d7c3968f8d03361c04330865f105e13ec456487386be267c279951f0eba197c4d143bf83c20d7c19a866501a6031c1df925314a625fc4ca884503723d72431c4ef02b10de6465837890b713246c0417b81422e9a0bcc17902f61faa303cc751d323652153c5392a550576153815c890f5264243860690af17ec52d480786ae06b416f869d2ab1098e1318edc8f030cc43c047df8bd618b4340435b8a8e12141ad88070ebe1f7c37786f50caa1a045468028908f0d6c403875f0fbe1bbc37a865515421a0240cc8190725210635685ac8f7706349238a610f7622da41fc811100d20a623f94b08e9b1d341dd481f8cb2245a05fc33d04ae02fc544481b8f2a1f5a129d24304f108561b092ef0f0a0514969882f042a094a002c24b00091f5e29196028f3f075c79782e884cf07840d7823d04ce05fa3adc3350c6e21ca3a6c99b0e211d2e0f08357138d1c462e586ffa52e0912373c00b019d1ade34f86168d471b8c2b045998b56082a0f6c78503da1bfa032c4a7070e0cbca93865d08da13cc9be806527a6166231dc38716f617662b285d88bdb1bbc40885810d6d176632c88d48b870b6449d40eb89a2026c07584db1bf116e618b83668b57036c34044e1808e58a2267c7850c621cdc3eb868f09c21afa0f6d2ef0caa1f3c3c28361028a1cb434786950e6e0c4c0f68f01099d169e196932c8b33170c4f7457d865e0e1ca93865d08da13cc03285e713be28722b1c6e505b2158a2a7c3870cba549c4dc84f30c521e6433c45158bf20b7c33f868110da18a434e87190d560ad4a3b42a98d660b8c14dc5f90e410a16198814506b20b6412e94e3281e0a6c7cc8f9705021a7431d42638f4e22449b940eb81d60aa4131809b0a9e145480184d1063615f474687950ff221047ee82851a3515f65e886e70a664b7c46745158bba134428a454f81d6026c268854f1d1a1e54420883e8a9f13945f545158afa2cdc4c5881e821b032432e953481d7026c13182a9021a134407540ef86c203bc10540eb86ca166428a85a701d617641b090031342215c3a68ed7181103ae19a82190bb205141b0854f20064bbc3c2885701d617244af937f22521c443a145a786ca16642728e6a8b3315441c385830e6e13cc281950513461aac3ac86590051140e39b8631070e0cd40b887d70f0a2a4c347802909c3169c2cc8c10821b0aa4131809b09a20432232c3fb0c5a17ac34080e11bcd0d3e19e9636821b0d3c2328e290a66233c420879510f639b428a810d2b0e16ac4a244658a2a222423283fb200618b403889d909c20a142718db689c31d3442088470f2a21ec3ff963709c23e4c67044e1821a27fc34c85b9126d119627082850bba2cda1a7c9af069e14542f6850308ca38b46fa8c548bdb197407c45038a0614cc4a545038aaa210442387ff0a063ddc2728e708a0721ec19e8c73026a247a1a7c3650a060d3c2ecc5dd16a1140e14285d9166d0d3e28a88410f2a138413485dd069d138635188470ffe27fc42085150bda1384281879e8d4717745aa45ed8bba2b4a267cf0d04150afe2658d8285530afc04d82a909a22e942678e8c85531d6c154457d9d1a2afa266c3c5289110b6b2a8e588553026c15481690e950aa62a88171057e098c04d82a909a210b44c586a31c52233c42087952b22206a154c4d113160aa42f6851509990aa628a82a92b220e1c253883f10821e7c3ca857d0cba26e4431882901b64c9a154c2a908870b7437285628553145441f88410f2a21ec1548442907f0a144a5479f907e210491687950f3d0afe15f875b10b5215e198872d0d661ca4a82862513651f5e39b83870f0a4bbc2e4837284d31cb41af8f8d03c20cc413494cf01861b640bf8ea7125d1d6e268826306aa026c2a883fd1359138628a8c191a362be423287d6857f026c3a5885709c21344131809b057e05a44c586a38a2a1a8c41f8841245a1e5449b92e9069d0afe0f0832d06aa1cb432e8f5d138a1d6c47f82bf0f35138642b809b09a205a428a898b0bda20fc420922d0f2a)))) (q (q (ReplayFast.packedGroup 6 0x7b60f689ac84f302240eb40bf80ca02fc31882a913b2042422d8279193e359c6c08d5701fa0e2c89a4279817e0194154863113b209e466884dd195d09e605f806501fa0c5c31887370b061444279869902e20d6475287970fba09e40c28211014a02a406988a702cd0aa603280bf280a0aa46158c9f1ace2c2c2678d9b1aea148c1688ea485530ccc1a082a9076a00943fb83ad19890ed61a082a9068258dc3fb8887029224e46f74333a80a02fc03283b5067a0ccc44b8ce8876b019463d84cf15a90cce05f832f12723832197c50300c9094e18b825306d502fe6ca80bf06820c92154c2a918910c96703893919c502fe05f83251cf6400c50d856a864b02fc1928d9b14361a4a192ce7b1436398cb0c87a10f2a0c6c97c8e4e817f25d473b8e07064a302c49c82ef017d0c96119833d12710aa649c8c0a84673344605833d139102fead98c6280cb0ed403280bf04630ccc7dc415d869a1c940ee865301761efc0ae823280cb02fc1da806504622f7c26f82a917e508c603280bf076a08c43948bdf09962f9c95985810bca290a118c06517be01941da80bf174e08c45fb82f386822722118cbf30bda237a032c3b500ca02fc35982e5053504de30692e880cb02fc09b8169104601941188b5b124e34fa118c065017e04dc4118169064a137c6fd8d29168a148c05095e11fc907b626a8f7e80cb02fc1da80650bda24ea032c0bf026e208c0b4806516b6245c9ba860680cb24dc1da80bf026e208c0b4806505e6245c4bd83430f26137c9168e450f822d1209bc231076a02fc0b881371b36359c6cb81ed19f20d1c365931b1d1907b611883b5017e05c409b8d9b1ace07b443a80c91aea3a341688c2a83db08c447f4137826e07b2118c32f06820c64118836a865f02fc0b883b5065e24ec0f6c33325de17b432c81ec865f02fc1da813712750c7e2318d9a860b222c3d0856c85e731dc63d85ed18da132463142018a5618bc3a086ab1f720bd431a8387083a4c7401441f38e224a920d1cd4312b639520b0ca0d1161047e7ce8447023e1d7205fc3b503e602fc0b4963d02c22e1c5cc8ac1178a095c08b834503462f7c28d84dd11ea530c5db86c511d1068e4a18161876a02fcb1e816903460584179820115d2249c674426da6ea3fba100c3b5017e05a40d1816105e658f4197826d0402245c3c9922d1fca52ac56a426d96be39547068117068a146c26e88f504da377a179c32f2abd05860d183b5017e07ccb1e816902c224ec35e89170f261e5c91687dd1fca0a4c5a286a116b5080612b831f068e1c940ee82f30eee245a0b0c10902d258f42be816127de04cc19289172b321ddc12b86ef01fa07741a18f1705e5068e1da80bf2c7a07cc689816915f60cbc4bd8e8d0f2652ac9168c1b25ce347205fc0bf174e07cc46d40bf83e602fc64f8c91060a334205fc3b5034602fc07e81f319f2095c0b8831f02123604a1a94c30d32122c2438d9b068e0804893448792c6188c6ba8d8b1ace14e4243448b8e4a3c846cd81f907f618a479b41a3817e07cc67c89451b2d02fe1da81f302e202fc18f810901fa122c19d82570346092c27b854f287a245a27bc31f18c650d410081f90e4a3cdc63d862907f5122e0aa8d290a3e510c3ca87f91512306c27b854f019218eca5d8d130e4a22a41008255143a176424589d91023137468445d98e4a34cc7db84871a3902fe174810901fa3c944bd833b04ae02fc37787cf224a17643fc82012a063952377cc7712b6318a2ecc31f0fb654343df448b8c3a18a42c084ad091507ce2ec81f28d7b339426f8cd08bb30cbc9a7459993b2360426e8d568a9f14ac317847d0c6a24fc3a04231924a1fe20f9c3b503e6153c1188d9710b605c21b1c34d06c5153e0d682df0bf251dc3904231863607cc0d6823102e2032447088750c923edc9de4363a45a221c7548fef01660444a9a8fc3115908c60f983b50a9e39fc0b880c910ea39a42648e54845b150c48a41f383e60ed411682df0bf2145423e848301c607640eb88ed252e08c46ab8bb7187649bc7498dac845b07cc4ba8341045a31dc6728bf3049622a428f8e50845b0d0418d836b0fee221c116934316ed08b61a08171045a2724631422d86820dac3fb888729921f1c1ac8725118607741258e27025621d40598cc5045a22a40d087eb09d209541b14463880a35d20f9c3b503e6118c6cd8c7b17ee39fc19e824b0a2a11f4ade8e0c88c71af4231882e83e70ed438281f308c6366c63d8bf715121fe43ca92fd1ca9118e1c385d902e21e143779597102216042f7859883e70ed44178c7b17ee366c125833d08c633a41da8a890ff256f40f98e0d012e18bc23e917911da111a417c3870bb205c43c286ef102216042f786810b32038ca6343b5931639ec5f883b51b2a20bc69e816916b23f9446a87a0905f0ed46ca898b1cf605a45ac9489105d262e1da8d95131639dc00f8e630996393a4c5c4df1c9d0ac6158875092f734fc26f8d2892eb252c6cb46238a561e1431a87410c46107242dc0c910ea216a4b4c0fd021244a24a5c4df1b0125164ad8d8092872fcc26f8bde927739fc49bc4df1ca9249e7f287a1124b1e5448b491f9836302c13d8c76922f015c7468dfa91ff365c42dc85b1b1522f645e8d330f421f6c14943b5876a39ec1a087b8876b0ed469e833b0f73) (ReplayFast.packedGroup 6 0x14641b985330aaa040c4a4853318420c6c1b5814109b61fdc44384670f66305c635893118d217dc9de960d0c2e3ae43258453089e1b442c5803b059e43ec82583f322010dce61088f882a7054c081433384ee27e20a9c0d702be050409e90688207308418d931124390276272810301d61f0c075809d02a60ccc19e89c91cad0cce19280ad05ca1eea113c18d0da502760a9809d01d611a444f82270b5e227c37184770aea0cbc10581291162111c1cc85df082a4f440f584490756199a197c477018a234c4588990864b136c72c4153864a03ac23295c5066252dc0f1863302a602b46f38a2f06c2232c4a8857511a50c960758309013b571419e8177013a14cc4e48e20813b02744e5417785ae246204ec31b0a320cf43ab824b03ba2a2424c92e10fee1f1c5be84db15121fe43ca9603013202743fb81dd04960c6c19e8e5d1a5a1c8c416836901ee1fac2c5868902ed0c2623e82c987f617ac31586808207040c16484ab01d50b2616480eb067a09dc600824b0b76397a164c31b059208744e542c984ee03aa145c3310c6611f4a5b883d0d0207942f2866c84b74acc0568331296e379c0f281e3095a00a441e85cb0515040e075825b02060b2456c428b8a9a0cc4109815306020a2a164c3310c6611f4a5b81e5107a0aa633685c10d010a2e4a885df098a1234469425b81d6040c12d831b043a27ea12dc31b0a6a287c41e421d8ca61aea0efc2e5032a01aa081c31b01d6040c33186bb0ca6096a081c33d0496126407b833d0496126407f81df1cbe2a24268833d0496126407f85190ff21e54b01809900661fdc3e3888703ba040c4578e611a623894391882d06d214cc3f5858b0d12184c5d792e083bf2a243fb88870292077c1458e3e83bf077c10e428b84ee136c71142778a564e7210ec33d1512092c3fb87fd05920c2444388170b16145c29a81492c1a155426d868509c61aa49b388668437045c10d8157043e0874a844267867e1172124c525115108ce23e82df0bf24ca43da87188453197433f4227a6fe159493542258f421e54a284215a9f61c5a0dcd0a307aa42620d2c04f0745067600686e680cb1a948ef402380ca12ac01140bf8e0208a4732402380ca0cd43958023033a051405f81e10ae603241ae8f27114a09047c681af02fd02fe0ce8169017d068e886813f20a103ce07988d302cd054e0548efc817f0194011818d017e1acc1728f6302a502fe0328023031a06740a2833525a602fc31887370e4e3f043e686af1f32089401440bf804601940ce8215034a068c9a081b90f72359c6c0852301fe02fc4a541a5831a051419a872b04ba0d6477082d71f323a841b981b5034a4d649d581d2844b179c06e8f51126506e66cb89c91ca1068e6158c631e5627220cec06502e2008c19a818d05c20ddcb2692f706021abc923899501ba171ca734153a48e0b944d486871d4103be2e48028817f27245188e54804703bc05f816900460d44024402380ca03bc01181531922339457487d319d21d2413b415382a6008c05f80ef06a201940f083850346067412b81b91c122d6c2919485286d06e613d8b58833b344c57d85232a1650da0a9c02301de01943a48233033a382469f81531cc90676330819d0d9a242438488bc833b13546994023817e03bc1a8806503c2086419a872b0cca0efc06386d90e9625fc0ce81b90046233c80d8ce88047019405f80ef077e0d440f08665018e1b640118255066a1d2c0bf820d030a089c4bf819d0372406c1128b2a844f3834112c5232ac103be03280bf01de05a42a98ce32b2234f44018e7b044a2b544858c62844b0c845ac8725044d054e29183452c8503be05f826701de1af4032822502d2068c124934100ca05a40d1872502a6144431883350516095c199428b8a222bec37a8ea48347068c73f422582a613cc19a863115261cdc3ec84a706aa3b7a077cce304ce02fc07781690492089473b4249923e2b52112cd3d06420bc413d87932b622caa077c26701de02fc63d8e0d1a864d04291816904ae0c845af8ea5022e1e4c9168863044903be03280bf049203ba133c065017e0cd49a7423396b613545a740ef91c639da05fc065017e07840778c9f1ace148c119890110e6366c133866519f2095c145857306ba1924120932f07b2362a145cb0b2ad63f92133c0b301922c2cab58ea88467327c0328233098e26fc0c2887f19f108ce6cb8c9f00ca07841198cf904ce366c0b894750ae603241ae8d8b07b20902133c25700ca078419a835f1d4a558426a8793030a362ca42820d15622c2a077c065017e03bc0b88eaf03c20cd42b980c906ba195c12082670eb616b2077c065017e03bc439823329760c92077c0bf04660ba407794bb051605c403281e10ae603241ae926124b209048f083d928250a2e64889391a2503be05f823301de0cec14589c919a10a2e05f835f00ca07840b880c90416090408881a1051503be03281e1066a3244689852312720bbc79e9561028a032444a818501de2ac4106423380ca1d9c33240bf80ca02fc1198c2b1ace0aa431885230b32327c67c80650c62095c1a18335065e366c392833381fa0c84ab0814f030a1e4ca12820e85533654119c233017e019419a82a9066618c4402874313b2144434c8ea50f2e1f7414988111a510cce05f8f2b06490aa605f82e912d1)) (q (ReplayFast.packedGroup 6 0x61421784db128e183c0fc964f17c110be11285191dae0cf4aa887950ff228b42ee84d101d60804217856f1cda2d8c4878d46885f2b5c4b18c6e844b1344100815102a6258c6c6420181d6139411281530402136c72b4259867e129a112c2250a2e136c12c842f08c64bb47768d2c88c7089412c842f0a2e13442ee8ed70a720cf419d8c711a6e04349fd442f89b605446c24259a896089611284e50a32134476b8e7106764bb46a4422582a213946d14153a7f2054611280eb02a2152c12c856f02a64fea167c4db19ad0896112801f02a611a2112c2250136118a12cc153085e0964075809902a2152c167425982d2096421780eb09a2554446481510f26152c91684e512dd10be04c842f08c7054c231801f059d118e0a984e519d510be0b4822504b3007caa88793245a13440a9896716a108961128153289653cc72b422589a2054c112801f1cd908963c6815382a6026c075844308fa118c254842e82a7026c0a98169044a28f412c84d10b69096632e95270a5e11b43628a3d01d6134423e867d0c56187c4dc85391212139469b4225844a134412c85b4844b134411282590a732d54a258b52844b134412c84e51ce208944b245338e4a1c8c744442f85ce17e4994867f04b6173429942c9885e0b22299c06b04b6090c0cf800b25290b26164867c86ff0dfc3c2452b8dc24c7228dc4db15c912a623e8633265112263ef83fa88cf119c56b44559b0653cc65043ad93ce30cc1a18d0082cb566c32f816481730eb46bc4009801202de22a80b9016e209c3b884a90d161222289c6751d91066e396835f064a3e340cd898f0c1e18dc34b800324750e0e36b83828a0f17dcaa745038a82273a252c2df0949006623e8018840308c410041edab8a07b21bcc56906f113de2b4880689b357543fa432581520c920ffc53703fd09ae0818c0a813309ac04c44d789e62952267c51d1505131e7118e2110663302262c6191b3d129e19e8ada894b0d7c3728fb488c711f432e846d0db6118a24cc7930f2a585491688871169122e125889a88bb044449540c7818e299a20ac341168105d60ba8ad68707223441b40c78e4a135a053c72d06be3e3419880ad014e0bec3cd40a78662078405680a7064a084c52980c7004d098637288b28137154404d817104d611d404c40a783ce030c20a80a70129031e06382608137026c07541b1a5464f1a04dc09b04d602640d880c90bf20b9450e87210d6a1ab40b986e90ae509de27a94da836306c413580990192082c1ae809b1eb24bbc422900312c61be49788fbc8363026c0d888af08d106c604d82e504d6026422e81b104ee026c2fe962e84ef026c2f985e90bfa09ac04c80c90a3211d41ae92b326d204a4091843b02e622c4507857308c21924b19960513c506c613580990192026c1ae819308761c8413b86ad0706122c0d887030e3d122e0eb81d301c6037404495fc887703241ae93690252048c4a888b10609064e041819284ff10ec84440f986ba05140f08ec7066209fc07c409b8136127cae2448783d2091a23bc2d7273511d619589f68137026cae1445d81920d740a281e1066203e40568f2711490efe03b928727e223821c1c5db27b1026e135809901920d7404d93690252048c458830512a2283c23b95d4864b07841988ea6860b079c9e8409989a202620adc5fd03b10266081803b0132056c192838302a60cac1df95c305c60ff417f95ef109a1e849738e2f060a46ba1dfca052b850c964d7815b8206026422e809b02b611f412c809b2c7a0cac19282e32566534c43e846313c6192420295110d86222c08b83bf1a45096604d801f0a964b744da862b04b257520adc15b02050efe26d84e30b86045c682415b82b627ec2028ad8864b272c20289cc82b7007c23a8325003e14dc1a4815b077e139472b43258136152c0a8832488eb02ec4e544679676194c5b2445d813200ec22e8a0701360b8c43e88c688c719f433f85e5085d117601d95ce88b72d845b1926d168d0f669428a76877f0ca43de415d8292222c44788910f921e9c0ae43b59c46101473043ad880a36921d5d2b30dc623942838655155a00a42f587168593195401485eb0d010a2e28b8513169505d6586824b1585054eb1e80ea82070b2401d894901320eac0a9838501d6040c13b82e3075a138c26d8823051621f48d78c1716de25ac0ba43ad89b631a21d5c949140a02621c2c4db15a102669fc803b82d2026401d8dd286e706d4252409982d2026401d833389b6326a12dc1d3008656a204cc09900760ccc0b4825b12c6136212dc30901d5096623a88cc813b194c6bb409980760dcc04e803b0a321544075833302d22444392834b0ca60524445888f110e136c3ca887b0f92360c4558d87115e0ca428692390e761ce467a80fb01ee183c2c5825b174607743b2809904b10dce075852b273a0cce0b495c8813b00ec0b48e148077027401d82c989b6301a04ec4e5013a03aa100c7850a5611f410088eb0c5e1a3c35f87990d01027604e803b06660b24167c4d119b90b2623e82c9059d0cce01d809d12c60b3e26d8cd4813b00ec751809d043b136c66c409d8636087200cc0ad0c6657f400c403b89ca03ac04e803b02a7134426d8c608077027401d810389b6319201dc09d0076258c4a4403b813a00ec45789488077027448e81530666) (q (ReplayFast.packedGroup 6 0x1a8601d8dfa8d2f00ec5a24693807634a2345c03b1b011a2601d8c628d0f00ec729466580763952331c03b17cd198601d8dce8caf00ec5a746538076362a325c03b1cc5191e01d8e668c7700ec734463580762c72318c03b165518ae01d8afa8c4700ec574461f80762c2a308c03b16b5181e01d8b588bd700ec6cc45dd8076359a2edc03b1aad176601d8d948b8f00ec6cb45c380762e1a2ddc03b197516d601d8cd08b5f00ec66d45ad8076327a2d5c03b19c5166601d8ce48b2f00ec6734589807633a22bec03b173115d601d8bf48adf00ec560456d80762f4a2b5c03b1789155601d8ba68aa700ec5f8455180762f7a2a7c03b17e514e601d8e348a6f00ec71845358076387228dc03b1a39146601d8d748a2f00ec6244507807631b227dc03b18e913c601d8c5689cb00ec61544e3807631da26dc03b1c0d134601d8e4e898f00ec73b44a980762ce2253c03b1989126601d8e3288c700ec5ae445580763772217c03b1b350f2e01d8b5e85db00ec73d42cb8076383213cc03b1d0107c601d8e7e836300ec63d419180762fda0c7c03b1bb104b601d8dde821700ec6dc40e9807636b2061c03b1bb5021e01d8cae810b150466340138a860cfc08b940d25d20bb49db4001950a036c0008089010a06b4aaa84630026000404381e1248e2a141ab83cb0396263cb0381b1021229ca043c18f010e0f2a042c001035a02140c7808703a102161ab81ad08c65554009842f05ee0b2c99f800110622a140428a8d0fda030c09692da810b06b413c400188c65554009842f05ee2a141ab84550216170454685ff094a0b7c000808503c2491c0c88e4709a603a20c8c4dd01d1042e23180132aaa10bc54281ad021608240f8410b88c60844958819100265554217832d03c2491c54280c9021605c424c865f107d1266542955528d612540744455aaaa118c009818f042206b491e85970c210f2e22a821084cb44b489e83cb226d004e0d6835708c60bec0f0955508d21ba44bf8013041219bc0ea810b81ae2a12009ca850186118c108818f03c2555423486e904ca491c54281ad0932072c33985fb039a4cfca3580130b22235c89440e981d2555c08544998b562a12234c62d2ae1118e0698a84807b0d0401e4455a47a165c0ea442f83c255b4929431f9b0e0c7c26e8d5c870b1bcc7df431f9b3e0c7c6c343338dd205cc123431f80760c7c6cc84cb0c82364218fc333063e3642199c03b1af60ccc5888d991b0e0e146d38ebf18624b9c3d08795085e137c6d1442f807617dc6cc8d8709e613d4240857b28864be404b8ca5175a4acc6f38a3b13b221b425684f0870b00ec6cc83331622361c27d84f909e613d46bd8405113a30c43c9944325f232945d6880d19fe045c3e986c312fa368a199c03b02d6366218fc4cb1b0d0c262cb923c85df14a42ad42d18e5e1cc401442cf8a823162166c31d01950a2e18d93d525f90806100821c844b14a445d421d86be51b2100c9992a4105e617a941082a73cb40fc81fb218105468a88fee8207219474c8c8281d700ec71a95891989019601d864700c902ae15186fe813b00ec615831f1615026e29d94f4813300ec71b40858dd63ed2024c09d185900ee04d808502d200ec08180eb013214d405584db06521464024821915ca330424c84e5029e143466a80fb01ee002443c894709c6183c9728caa815703ac08180852c7a0124167408581d6040c23e803b00924fe406484db02a210ec05580e5010a138c655415189b613440248cce820701243b94099840201260a994f30a32138caa881510a6a27d40248db51aa6126410e404982a605444fa85352aa21e7444289470c1e00ec0bc94f3044a1464024828b093202640b489d90205026607595c901322c1a145c9d9098d05460a995510f3a22144a3860f02f205443f889cc844b5714aa8962f0f3a22142c4421d82d2231a0bcc1530a3253ccaa8817913ea14d422a8169168e126470f417982a2396a0a9c519009255443ca87f909b6054473085352a06388c6c3849902d22d2a04cc2250875012601d809906a2012404c851902a2273429a81692b9e054c4e5409981320c2401d80eb2b92153c52040998076054407581790a320c84aa884e509b61e5404c87f91dae0874513854f059905e6075803b09a2136c04c85dd02f2153c145890f05a10a2e01d815110622c920bcc15113990026443922d0e4a0d347548fef2a2221840bc8008843b05446a58a2d1b49040e1458a6c813305446c4403b85de026401d821d02060c26a8189db0ff1040e0818dd2843b040c10e4225810a141a081c09902d2040c04c803b09b60d2c28c8ed7044a35c2177c16901310b460a88e6e820702640b48151013200ecaa887950ff20d3c4884099820602641c2422585a2554204cc22502060264177851b09b651443c9888702922cd2177c2250206026407585190a360d2c76b84db168e2c1cb1e8b4a844b040c0a88a9682a712647524103844a054c08185370a32554424c891c844b054c10ec1511d81054e0a984db080a02640848cc12aa203f43c98907224d054e04c81530402285c973420182a208720a9cebb02a3026c100815302a21f3c01d42018136054c3b9415182a605442ee851a82a3054c0a8833282a7080407582250612054a112c0eb0a3255443ce8885044a3b5c79c82ef2ac2) (ReplayFast.packedGroup 6 0x20f430384d105ee51443c9922d0b25134639885ab09a2176241ec5ab02d21764398945113ea1e5417687f904160d3c06484fa906327d42d542dd85ba20c439885d905da27d416b85aa906320c42ec82dd85ba16723c5c0230f1520e6088892b0a8214da268c27109a120c641886070e620c747bc92ed0c9520c6418820b019213ec19e883793921342418c2bb0f091bce379926d09a11e2e40b878b0b55205e0b4860705ee0b5412e832b0de621343d085928f17512c3794765a8ea1aea378c5350a3e5882374c1d929d607422cec82300461d9217bc2db035a205c411835106ee10dc17b82f902d220e43c595070786035c06d85c903ae0744476859d033e216437886eb0dd2100c50a481785b6205a417c5290045209e13c944b03e1205e1ab837705ee3ed2409c5750ade170c0c8928f069a30920a9c15322f120461ab94ca8cbb015c34345e38c92197413c89830a71108621093170bc611c2406c80d028204f4822480da16604fc82148079a9e27246d5480381fa16aa3fec7fd22560f8489c47fd87aa0f2489747f5930e0f5c1f6920a8fe30e7caec89728fdb342c6ac8dc706760a2a2f3c5e715411f862d685eb0d163b9c35d47df8fbe13941a5842e8fbf0d0419e81b08fb3030c09686cb0d791f260969651068e1f223eac0ff0b691f263f5832d1f21016618c805906d51f0e2d6868b29e617aa3dec2d714211ee64e485348f6716244c184a68f3703fc34546478c8e132c3434567804617ac37a833d0acd00262a1800881732c3c05c8c2e8f33457409f90828f1b429c228904c837306e41f483e7079e426a0dcc1b907da0f5c901478394ca0c6c1b387f70ff248b43ca92fd168e31943bed2e71c3d1dee0248da08ee72cbc6b5885f1bfd0e46a2d82a10b420e423b8d26d063d14f629e89588edf0b4c700475b8e96363a394cde109aa3742186c72909ca0d2430f41e3861a253a052c1e3014a025420b8a7489b7136c3ad816f1ad11d6e6fe875b05e6384a3adcdfd0eb62cb426f8e0f0ede54c462592fd0f2648b49738df08edf381418d875b1ef22cb23adc16b09b5158618d89aa87770eeca5985cb0ac11cc601186f28d931b2437642b985be0ae2376c3411f5508e610d82388cc71c9c4f8826a8c171abc2f5833b0acf272434345078b86064433194750af90dce0c885c313ea1552142c2d704ba0d640a28331050a3e647cb86ad0d3a0dcc4aa44ef85ca1c7a25ed07507c60f5c8d844b9a0f60f5c1f691ba873b576450c436f804615d2146c36f051a2b0a1b7cbe906de2ea4b0c87a10f2a4bf45f0436f8aa609f42d5832b05c60dbc19c837686df154c13e85ab10162fec5f4874b17c10a360b5855284fb2f84a218793245a09f45f495bf07022e6c4ce8bfc84fb09f4a798bfa84fb151417784dd09022ee2139c485175108e608b836f09de2de20f5ca011659057e23c868082770c2c00382988207095c07e827281e7008c05d86f50a8251443c9922d25d2034497684430a0e135427140d18c5602ec36940c58bba21942aa40c180461d9c0b4878525de17241b0872d0a9a05140f580d126d2031406080c901a6036c11c94791f164dfc2b386090206111c22487e109ea04ec0e880652bea0a044a080f282770ba40c18a6f0eb612f2081c73122da477485682e904fa04ec8a140d183d6008c3b381690f0a127c25c839d00e2057c39886430206477490690ad233e139c17481412646450c409828d0f0603448c2415f873a01c43b381690f0a048c0af812903d64bbc1b08145116217244248a1505d23e2c2b3860b0bfe060c537439d8ece05a43c284b90246057c09481eb0dda4bbc1b0872d093e0514422876f1162212421d839d0312063a3b7c0230e62190c8ee920d215a0ba41eb8141032a450c8c2827d005e08dc4e1919e83d7008c3b3816906c2153406b80dd010602240b385df03d610ec0f387310c8609040e191dc83d71e1497780710ede4f440f58f8a8edf1cc4321876f238644248cf821f0dfd1d9e3b387848edf1dbc3fc87951d1a040c27380e88edf1dc43b747678ece4bba3b8c52310ca02842f587d50d5d1dbe37386cd13fe17723b3c16912c6197432a807111961d9c17485ef032a075404484d88ecf1954465865d0ece038c2f782430d011d9e32a88cb0cba01c42f781d68eaf166c2d0868082071b6c2e381030a9d03361988313125e033405487568ecb1bcc2d5944b098d1d6e38993808eaf0bdc93d459389f64b9c29b444d81324b9c0d841a789ca4b9c28c418b87ae00bc06885931d62069c3be877b255a19ac0c58e8b089a4db22d5c5ab010a05ac575474b8a7a04644ab40858e96328466992fd0f2a1fe43ab874b1942334c97e8793245a586466e92ed192602149744757804a33ba3a5c16f0b5500ee01d8f74817f00ec05f4749807640da011c03b004505ee01d817a8e8700ec486474180761dba39bc03b2af11cc601d940a8e5f00eca5d472980763cf2393c03b1e551c4601d885c8e1300ec69947018076241237fc03b16ed1be601d8ad48deb00ec63c446b807611aa379c03b1cf11bbe01d8e7c8dcf00ec70546e1807637ba36dc03b1c1111c601d847088df00ec23746d780763912369c03b18351b4601d8c908d9b00ec68946bd8076342235dc03b19f11ace01d8d3e8d5f00ec6a046a98076350a352c03b1b89))))) (q (q (q (ReplayFast.packedGroup 6 0x3f5c4ce8091067605ac24280db187a0d7c3d49531043a0be49f686c50482068415987e90f4e052c57087c11959029629d86c88123024467986bd02d62bcc19f89c91a0902460b786bc80eb1ac49fa406f99e6356c3e98b028073356c6a9926d1ab9004e0e181c50026102c156806f05a216841b885a507360c3c28582fd0e560c2c11482b700ea06f494a80a50072048c0b585df0ae605a40648107012a192407982a1012e0b743f087430e5e260c378403983860714009840b055a01bc16883970b4a0e6c2d082fd061608a41e282b700ea06f494a8219014a0444948812f0542007404883710e5602c401c881281230dc427c872b02de02c417480390e0a190447784972632200c799406f856e07140e1801308120b8c11484b1096a102c03a82ad037a4a54052806f01824d34949812f003a05bc04882e9060a0394a3c823b046a24bc18a833707ea4fca19bc67b066e4be426f879316c2227474243379a56387c72d8d8327ee395a182d38901620944769409182de00740de82e5060a03949c480b104a21f349948091251a283492f9330860b3ca4a3c823b01a608d44bb8313066e08441fa85a10c7a4cc43028a0c818305ac037405986820162037c2b7038a070c009840905c608a425884b5081601d4156929500de0e649c480c10246177c41d830481830adc1718075252a4a4c060884885c705149a6876281231064304848680df07140e1801308120ab415b8075252a024407280c900de030611a80c08123008c11481c50386004c20484b1096a0ab415b8075252a00fc17185df01223e02171c2b700ea4a4c097801d01620784060c17106ea57b41894013838607140609297055a0adc03a92950386029400982e3025a05a42ed80c901ca03cc04b803c85c705ac009415191ae48e46594013856e01d405282290342044400986c5096e0b8c1a98af302a234321a9c2b30fca1fa43ca87a706a60d147f781590a8237021a9c55b0a522c8c4218b1885c718d409686bd0a863cc497442ad8386029411481c5056e01d40d094090ba617442e681b90026153425d84f50ab619fc0c740f193921a92009c111025e03c425d852f0a8a18d409686bd0e6e4ba43d187e705660ab43ec8257010e0b8c00985da858319ec04d40a584520adc16081c301490b062a5807500e20f64078812e814b08a416082b705ca02941a940c1a52e06e2052c0a502d603021a9c2c1056e01d4114854b06be0b849a6812f06a651e43af43538e5a0d7c7c6801d02e2152c07280b10a4e156a160c22906a6152c15b83551e3a1cb403a83752a3e1d74a3c82370cbe0b04ad388cb06264d341c7435384520adc17489630a9601d409780f12a620f62114d287038a070c204835306ee08a46e884cb1b8d08a60e282b700ea06f433f822914dd0dde0e281c308120d4c15b81a102220ddc15b93be86ef198435e838302590d4e0e281c303710c961e483d523690bc60b5809b0dee1d9a157c4830ec109a61388688835f12a437c81490795066e36583470e4a095c44387e305e21fac3a782af0df2076ca8e40cd8d0a180436a8980814f258407940a5864a1cb41af8f8d131e0784120819b014e0cc413480a5035e1b6406643498a8624aa176c13d125505ee0bd85dc818b03142f541818652060216ec31d064e1552142c321063616b213dc1e101b603841a98179048103ce01180f284c3052428c422f8d6a1c820a5c31b067603f412b82ad0fca1f9c3ca87db0ff6052c2bf81030b0e0d9a079c60b01e6008c0b4846283a749d414940f38136501401186af045e165c12b8117068a03cc13c8fe504f61e8c37787e7055a068417385f903a60614a1740f38046165c12b8117068a055429c80fd064215049c292e912121e843d287a30d8a1e543ed87750fce11b40108ea50526040c15680f30c9213ac276818b08bd08be19580230d5e0b8423a8efb06ee1bd413c83011fca1e843ca822f0dde1b2c4f98538845f008c2fc822f0aea3b2406e9246845f008c32e41278b121f4c2cc409b8136295c0938607022e0d1411785370e621504612412782d2049a117c5ab024e0cac398809b14ae098417181690c0e0d14194822f0f423f943e082ed003e192a130c83d098d08be398852510f61cec3ca850d0136295c1a28723109a09543df81f51ada154a093c09b14ae176419d88368137026c2d5822f0bb20c5c093860710721342117c1270c0e08bc176854305ee13ec1a4809b0e6216ac30a84d0845f1cc404d852505ee13ec09386070b561e2c263801f127a192a093c127045e400c2ce422f845e13ec04d85ab0bb20cf44f88730845f049c04d8023019213443798579094a131a093c2ed013605a42ec88310e61026e04d883f0c0d026e2c985d904ba0b7441e84c71ffe192c04d84fb024e0d0413082ec824f164c2ec883d098e097416e8fff0c96026c27d874904c2032412e82dd1ffe192c1ac85d905da14ec3a994f50d8a4b1429b928708ae43d204dc5930bb2097416e833d0e92049c36286e501360bb2093c2dd06b24b140d08ecb024e04842c985d9067a1cc43dd85530272092c0ee87c7045e192497782848f7705fc3dd47498e62222c4438816850b164c17682190bb214dc3a48669118640d41428552907f164ca02483d80461bca40bc84d02720cc42a945938046205a268c7310b56) (ReplayFast.packedGroup 6 0x210c35240f182164ba2042d63d01d100960a5812d021a03c40128085021a03c44ce8c13090a0c6c0a880f10516370c133835482a3151c15b8382804b04b4086802502a1052e096810d004a052c0a8cc431b9a0cf4145414b82a203c47eb80f1090a1ca4976812d029505460a880c3025a06ac0d0828b1b950686096810d01e2133c5d98c3702d62c642458db482a3030c096810d004a06840a88c431bd2373419e84ce82a303c424280c302a2372c14581ab867a0b4a0d0c0c3025a043461e8de3067a133c6e3412d821a04b40d08215018606ac61e8de3067a092c18e8371177106ae0d5810d1882030c169855d186d0b4e08680f1067e05ac5654151821a03c40a88305182506ae07881ab01860cf412582e3177a0dd41ad830b0d0236c43168dbf06a603c42a387850eba2c8c18092e70f421e5416987d7012e491c07e8cb286b703c41ba854706b61e143ae87591b7e2c8c17a83010cde4b9ca5b82130f4236c404b881a86eb188432a867c86b717bc0618353919613546ea43058a8e211a171c0c305c615745d942e381860546078852502a202441be835a82a31adc292831b1fba0e4cb1087f90c1e025c7e081508357030c0868025188637a419e824b063a2efc35b81ab196908560d0812d021a00940788375060a0b8c6218de90a8a092c18e88011b9a2efc1a992fd265217e43ce860f10a2221410a430581e20dd40d0810d133a02441828c41186e3b9c2658c03075630e2182c0f1133a02441ba812d0e0a092c1c7830517663b9c2658b8107562ed21c7c48901e226742a3810d1f960adc2888383071e370c58c893d11f632aa1c7c4cb25fa1e4c9168db725ce2c6a1c1c6e3141612fa1bac0f1004a37940868085987a05ac04241a1821a009407883750152202c61e8de50b56092c4ce8bb9095602440d094d886eb04b4086802501e2030c93194d11fae2efc1258c42825b043401280f108c2121423d8c3d1bca136c6dd824b0a8e2ee409688b90a520cd41b08805163e18dc312843911961074394412d81e20c6c0868485187a0cf46f1812d01860dc61b881ab831e063477f8090825b03c424280251bca043461e81ab01e212140aa8084821b03c41ba8ebf021a0cfc09643778f2a1fe4b0b4375804a043419f89c91b990436012810d11ba03c2086c0f11d7e043458f43719bc61adc65841518f2a05421a9c51d0a4236aa185c63302bd063e16b8768804b0d4c2a1818f061603c4a68848506820d9418d82f31766009443893bd0fee201c91682311dd2042446b8db508a644fa185c30b06a50d560b58b1886170d5418e854301e20c2c2a2818f090a5034048837101861bac15b845d097d0dc61a089c913a204521aac3411392372a185c30b06a703c40b5834113922c620d5c16b163d063e1a0812d9392371a086c16b01e3008c22a831d021a18d41b886a501e20d4c096810d0046115450d8635067e1574061410d81e20d4c096818f021a511419e90030186008c1aa845481e3024419d80f08217150408540cd86820c744f889c90726185c0d586ed019a4ef21b8cf790cc10d562ae86a486a70d0407843438e36293c38f433780461152061c0c3066e05bc6ad4337866e372442f8b20866f05ac061432582de0c3e0548d5886170d3418d89c91ef2370a182cbb9177602a45de42a7854e1e4a171cdd705c6357c09686c111b90b8e0b7812c822b0c741a0836b0fee221ca888543245a3ba449587f910f61e5491c8947246614342c5869b006609d408a811301161b1c300876c856f13d4b2942b38a8a1bea03ac39f2bb201d2156c2ad07da0f8c89742ada0b20f848294293877a005400b848e81531ccc15680f3090a02a44bb426585260992156c2ad0046121429480a90ab613f43bc85810bca19fa150c16b004502a60548022845303f43ea40a9845217e415686290c5e0acc35580a911a21002054c5f90a520ab4159873f11821c7c31482290152035c317855b0a923ca440593e1073e042417182b70542235a15bc7fd056e0a7a171c2df02650ade16f93ec856708a405480d70bf23f5c29487450e2e1c8417a82f90b92070c1208a5a81530ab431782290c3a18a42fc85290ab61524794880b0e661c1415993e1073e04240dc88d701521c5c2e4869d0b0204cc9f6868322324444353904e8153202c11482b30bf23ca429493e10372235c08482ad0c52156c2a494d10d5602a4462851503aa04cc9f695a9033a0a7a159c5f904523ca4a68880b0812102c94388ed1e690ab62fc82290d010a86269895e85270a4c89c83c7225d0a4e1e88292853f445488b91130e224362149c3dd225508a62428022821f0c9479d40c1a7ea008a054c6b1126902164ce8091067a08642a380c10636043c114824b1bc62c7c5dc8723022e086c12a8257010a0b940c683311f2e0a6453180f51b8e02a43c7874b01da01f46e883d929cd08a64ce814b86ca1fb2087c52708f63f2a060cfd70182052c23d810f133a02441a1880b04522e047498ca8845314a44ce809103424fd43a282f5268a51b4a9786710d8a3744146824b053d068634c81d32b1e148c6d5414b933a024440594d129b21a642d5958f1b8d043e087814b174253446ac414b933a0244087880b1932095c1a1852903ba5594149869927ea1d149a286711ab1030608780c118463afc6ac40c19016)) (q (ReplayFast.packedGroup 6 0x4a141f785d30a4e10f49e386390dee0b04340866880bf4a142e9805f024a4f1a02fc0510ec64a1405f82bd03760444a2d8007252e0fbc0de85d300f207042d48027011a024c02f8315257e03244768913052a1c7438380cf27b64f1c081c4b1096a0fd2067c0b30a4e10f42a784e30b8e1bbc19781dd067a092c391861126d6055a064c08d040a0cb49ed8527065e05c205fc23b05864a1203ac5d300f2228a029c67b01364a242a28a0c801b00340718023001a155c41783350e8a20bc011800d09020cd423d807500a6534439588050c1e189431b816b000602fc13f8109052e202c37440bf90de106400a92c080eb014c011800d0902009423d882f066a1fc440286250c6e01d411284ad0e3e17140c44075905e0cd40068023100a189407082fb08f61514029872b00ea00549b084190a1e29f44e940758046003423d882f0a8a1cac19a88050c6e038417d80db09021fc402994d100ea143c4e980bf03321ba203aca71004a4e5c473849480a720bc19a874500a620bc19a86371009014e011800d0aae20bc011800d09020cd423d87f100a6009439581e300ea143c4028625086a05ac06d8419041a005400e828f039612541de92a52a7e27a416f812e80eb003407082fa80a720bc19a880500a60034011847b09020094a68880b00ea1c5408488030559014e011800d105e1a444ca86370c4a1cac23d84fd01c2036c3488509090200947e986bf05220a3c02980c9017e0ee40c440c9804a0a4c0c4400d80465344006816f1fae20bc2ad85450192132c26f8e6a8087010c09e814120c9030e4178f230045020e20180c2802f007400b80ce8103416c09e90668087445409f9056801b20bc01183352a0a5364255880502d6010ca308251153a003496a404380460cd402182b702d6536438a880b02123ca407c80dd0392083416f8083010204cc54040f987ca102c0124043804612aca6c9505044a5344021400d801a002ca6f80e48087008c40585e90e3e17442e78109008610041d3802510060992064cd831c8e396c5258e56817f14142468a7b004d02eea2586f481232d2c4328abc807f512c253401386ba03240b5809b01224da40948123002611f44588a0f0875004e04880c906ba4da4091812902d6026c05d80bf004a120c2fb82af01ba05fc01f80e9281225441e181e70482004c38e815b020654ca078c1d32b0a23d206fc57d10ca1b3205fc0c902d6026c048835d26d204a443a80f30a4a048c3b38169004602fc06f816b01360324048835d26d204a41e281f3017617e43fa40df819205ac04d809106ba02ec10c80e3141e17e44a881e70482070c0df80de818b0644380856d0afa14fc06640bb812203241ae9369024604a40b5887501e6026c3b38169021a0abc01281f302d605a4064809110ea026c3b380f306ba4da409481230046043410c80bb01c603140f080f904820ba40df81c701bf03c48bf40c58a4a0b74062872f06d61fe443d873b0c1e037c47e8680817705ac0b480c9012221d404d876701e60d749b481290246043405d80e4821b149401180bf812e05fc062872f2c4102ee1e2816b0136024406488750ece05a41ae80f301c21fd43398675251a091412381c5060e0be40e0815313ba58ac1b9409182d6026c3e7816b013602ec23e84830e9a03840718169021a03cc05f85f90a4a009425c87f3092a0b94958828501221cbc1b587f90f2a21ec39d860f0422297c283410d82d6026c05d8483093a02fa05dc16b017607b2085c4e7004903c686691af049a476a05dc0c90176082c0b5809b01e225dc32d84770bf20b9410b41038d6a1ab419940f182d605a4455835d019205ac05d820b02ce040c078834102d605a4142852f1032026a081c0230c8d03c631d84cb0cc903a620481b9004902ee0b5809b0176009483680df14261d5c1d240c38b22009205dc16b013602ec2fb80c301ba0efc20440c382d6026c06482ae817705ac0f640918b5a194c3b2842e810b1254012406f8716009202bc257067e0c5c11c403985ca455a012c025010a176c02b8d5f00de355401c8963160626740488d53017635744ac85411aa101be012808500dd00e60128085007202ee01280850bb6354c0748c9901760c9406140e9804a02142ed80571abe202c06184c91aaa17b46ac40bb804a021402b8d5f12b6132404892ed1aa9021e1a382b080df132c6a94057804a02142ed805702d62c0a02bc05700de030a02bc085004a354c2a180570122021c4ac8d5c810f0214012830e80df0554012808500ae1c140374057804a02140748039010a00942ed80871606354c29480f10b062e8402b8793245a3aa40818c2301763542081c087010a0094581854306c503c601280851ab103a604280250bb603a41928d5c81d30214012808716060d342a185db1ab212140748d550dd60acc08889571aa503a601280850e96354a043c025010a05ac2ed408582de02143d08087104605a404880f10c69021e04d808701fa0cdc391945128961f1442a87930f2e030c30787dd02162194074810301221a6411941038136021c19b872328a21e4ca2580c301fa215430787970fba042c190810303f20b9c8d7410b864259444b0832d0122095c08181850f92083c44481db29365112042c09b0f2a042c04380fd28a2567422a85230109042e3ca882301e6) (q (ReplayFast.packedGroup 6 0xf65a380398d2e00e45a68091157a00f4035409181fa00e45a6869702de2c1c59a853f01222d2c1a088bf015a2b44066813915ee221ca4988b281fb2b9407e8b0701222d2c01c89f5169903f60b7869680d705bc58340398d2e05bc583869700722af4a688b4b0a4a3afc568833d06360d94242830515ee01ac07e8af715ca0ba400f85f91686046c078406b8d2e0c1457b94d11696149475f811f15ca512c12b8b492ac2207c2fc818500d5047e34b830515ee53441138b4a81fb063477f40ad807a2af4048824b0159024601c8b4d068202444388b28812300e45a68341046218bc4758ae502121a6407e88f3228607f412940398d2e121475f8ad1067a092c01c8091070e56f459488eb04623ee4317953f15ca0bd42b08097023d024634b8ebf15a2092c19e81ef169614940488b2915120da43fc860f0f2a074cb1081fd1052511c8bd40398d2e3afc568824b067a267400f80a915ee2d0c0998b4b0236092401c8ae4807b00345a58341040e2d2c4108885128e183c01e80971f8102b65a580ad157a149418e83410e4a22fc4fa9393105a0da409c87f90b16184c44387952472143459a80f703ea14fc3f580cd0ea21d4c346876b0c9e20aa056cb4b063a0d040568ad1134a2cd2056cb4b068207840568b4b06822ca404889f50302063457240ad815a491c103c9f115c90816902815323dd07e6130842e83e71a240a4853483cf18ec1e595b50361078e99281aa83bb4cc47e541db8142186421540ef8d1e03ba0e9c4792851074608580791b0901fe1e2807e83830f1423541bd878a11c20ddc3c508dd06e61e283b283570f141d841a7878a4c020d0c3c5075d067e1e285e0804b0f8c012419b87c200920ccc3df004906261f4802482ff134c012417587ae00920b3c3d50049056e1e9802482af0f3c0124155879a00920a9c3c9004905461e3802482970fb4012414787d600920a1c3e7004904ee1398554825f0f74210412da8c60e72094c01f0775049e3378308824b30841d641238aee0de2087c57709ed043617e813a820b166c14440cf8a960e12057c34d015d023e2a1852505da28c2046c59b0349017e5a8801f1a6a017c6c6401f819e152c00f810d0ab5007e04780cf011a54bc18082f512c654c4351854b003e1b8c230847b090212140708f6b004a48f4109817509ba136c70f843918c9023e067952f05ea1a8c2948fd7100a535c358800d08f64e0a046c0cf2a5e0c0c17a95310d46023c2a586e3021a156c04685fd0b82163433980250cce20143048343039e042423d92cf20fa50e425e408d819e152c086855b2a621a8c0478109020a190423d8f6b0119041606789530209043606786a30a961b8c27a85270c7212ec03b92bd020b033c37185fd0e2e258c4ce848105664d34a30808924ed040e1ed802481d7188c4f88462819f033c4de809a819f008c067801f0bd6023c2cb896304b21bd429c80230bd60c5c4968462819f286c4b180cf011e188c3158ee70d2d033e067808f0162258c067831d0076008c047855f125a1fe443d80ea819f258c047801f019316b43458bc710f202fe91681a70c3d02c6134826a811f258c047801f02e1023e2a586e3133a258c04780b109ae156a058c6e3011e0b9438d829712c654c44ce80e3146a4d84049ca5d03a1023e2a581310dc654bc17f82f505ca13bc14c85fd259e0734012827f28720622046c025073e043c2e592a527ba01dc83e408781fe360a02fc05f0136045c1a2821d04021b142f880870b5603c42748908810f0b94117405f82aa1e0c18d8117068a021c632805f001a39643918057043616ac12a82e50662063414c80f52c8a150470f40878136045c1a292fd01fe147c3cb84dd0f2200940a185fd00fa03c42d5880b05ca3b2402f8c7f059e0b3202fc09b00be092c146827d0dc616ac2778be10bfa01e626e802480bf0c6c1a2947305161fdc916877c80a7021c27480530e7100761948525003a184431583cb0c4620cc029c19b10f1007600e81f12896162200ec543003a1acca2586d0803b212c09340178bd6177428c86530d161c8c29282a70a19001e02885a9074e001c0288763252e0fbc00b85d30a02039400e928500f2070405688b1088210fc4768053011e244c02f848d2511017e2e98079271201d45109288803b16a4028929707de005c00e83a70ba6140422080e4803b4a5c00b83ef0ba61404072801d000e16a402881c10ec64a5c0de801700be08f411b85d30a0209fc140819f040e051c082401d800e16a402881c10ec64a5c00b81ad00be248400e808d271212c44cb408da52e005c1f785d30a02039200ec0070b5201440e08763252e005c0d6805f047a08dc1f785d30a0201e4003801301ca4a4c0978313003a081c058405f87de174c28080790cf6026c99880e500be0e9c029c43300a5017e45883a6802f4a5c1f781c1002e08fc02f867b013616a4028929707de4cc403a855a80bf174c9e3945b002e08d411d800700a21d8c2d485d30206263c02f819f0412189a02fc25f0502546200bd45b037a001c0288763252e174c0e085a9250a017c0468093086202fc25780170a9a3b2c2878a09033d005e02f801700a206f42e98501020e09fa05fc5d3278d024e2d481c1252e516c02f808d07de174c9e392850ba6034c13b8f9d089212fc2098a78811b) (ReplayFast.packedGroup 6 0x15442b7857503220b7476885c305b202ba058c06f02550166242847d0046000408f80590cf2065c78580b080b312140118461090611f4009809d05ee047c000816300b20c642f140598632016430786190cf21b8416586491305016618c805905961a84318851d0e7609c443c85bb05b2517a02cc0eb00b2041a075c0eb0a4204820b1c461027614642ee85eb028b05cc095c5210c3204862068426823f121424185f909b1034619681e11d360d440c1886a816b1b4c27181b10fa61be2038c1e113aa0902010c51b080a1aa2000c021000219c40708211030a3f04324848502e20a14013801301e6149403887df016a21fc4f886ba816b1ecc2d6407180261214013802101c211a4000867307f6038c038879e8003000423e8483025a029e0718174813b121401d4021890a120c01082e709b10086242832d0b4e027401094a902d217e44b080a701c60ce41a8852503b2061405a80cd8c5621fc31140b58c1a08a491c96450f26045c916851b0d520344754409d81c6144c0664021890a169c1108169003a03ca000c4850046120c94b80e30002539c0eb85f92846091405a80ba8003120c94b802100023e4c16f8483252e09ec24280f309064a5c06d80b50cc61392000c02101c6120c94b81ef090a11f408f800106623cbc0c682d70cea508cb1c943904223b0c07987cd26d2025c29095a1061a588404e400189064a5c242802308fa0484000810d0175048601082e8821b036c05a40218906121416d816905c20b9c079801d2a1e52cc01041078cca01bc16540d980d2078a051c0a30206066c8de40a3a366050c8da40958b5a3c6c2f54027813605a401382230e661f0c01d80130fbe009c11185250e661c8c76b87430b6a09ac05180ea804f05a416b803b06b2004c01392ab036a0254457817710ae136204ac359004e0b5c95581ed0bf2064c94380950906038c23e80d9074e021204ac03b00260d6401382d7255606d40f685f914b5009e16b825d0366088c3998359028a04ac09081ed0bf2064c469816305ae17e40c981071f7a009c04a80e101ba22c41d380f8812b3ef43de82d70bf2064c12e82af2a260e9404280e3012a4f4422388b70f6a06fc96240958a5a025420b869d0c8a1c74962884105810256086886f0e6a0252111c2a102d217ac343803b05e609e20a4c36f02d20a8434380130dea00ec13c834b0bd6092cadd92fc8147147c0a4888b10f63f64ac3858b11261ffc3ca853f0636230c91c850d06da00cc24887ef081e1044206861b0f12028a0f9c36b0fee221c4e481df83e61992032ca890ad900ee01d81ed02f62814032417b802e05c401d81ed088600ec0848229002e1d04099911a807700ec97680f28237094407c403b8076019600b817080773bec01d854b25ba26d400f84d9090617ec044875701f100ee399801f00760ba403240178f0a008c0b482f103da08ac12b811b02f6005a08dc2570f0a05a400982f10076008c07981ed07f617c4977865902364bf43ca87f904b2077c3938253044509662658ee70e11095e3c282f103da0fec2f8822b06fe122424180e3025a0212129c26b0496170a08dc1690076004c393878505e203cc29281ed07f617c411586d70d121a4c350811b040603c42a884650b69081607193a3040a040c0ab91e682c310fc0b0424d80b6519476a4249805e01fa123d1cb004a420a10bc24723e505d610b8175004a47aa008c5bd002105560aa908d02ea478a123c025214908fe0858d9c847b17bc2fa85f3291908ee584811719ed08e60ab81032116414ca1c813d20c108de6bc84df1ae108d618e8f0482a308d40a8815b212d08d6850819923d508ce8f481752121052e119816702964272119d0a902ea4822118c231211e066c8544231804a052c8fb422f89b638ec30c8bd483d32ea426284da838313cc27a94e4811f0c6c047417782e2036c43a41738d1601bc2ee40eb807602641a087b881b317bc76c403b838200ea064c2872c2d02c64c981ad2a6a07a40b985e70cf219fc2d180d88077159c1178177019200ec399828513e202c4075892d094d08be8018177045e16b4a2585c6845f400c117945128961e5427187f9069d08be801817704d6166419e855d0b6905de04d81710ac605dc0f640538d961a7c1918052807f126401f8538842b08540ba822e82ab429c0aa9206845f42840a5920a84570d8404d83fb0a5611f42b482c8844f022407c422585ea4e2a08fc5dd023e1b6a111c5b906ce0c742cb4221865a4d3a10dc5b7089e07f210bd09702a6428210ad0ab02ce4282107d103033643e2106d0cf0336435205dc4e3017609aa105c5c5106908260068a68840f081c83c81752371081e0ab818920ed07f60e181aa83a70adc7a741c3a62a06ea0e0c01302e1004600882ab1011063e98a81c08303002c1d24139a4da00f208fc139023e1b3419d855d0d41047e09c8181023e1adc2dd411f823e063c09c4181867e0cf431880130a2d04e608f800d0dcd047e18d84db0ad604e45e68ebf023e2dc209cc34113922f0a08fc11f02d62ae208fc33d125a2f0207ec0fd023e088c10f9152823f437c11090e281fb453c8ac822b21c103be0e181c501d1035623f8f28819b063497b40ad81a2146a048c69906521cf443c8883245a1ddc421803d026e1a4a035cef726be257430180ef01a9)))) (q (q (ReplayFast.packedGroup 6 0x77400141779e9e000a03ac075000505ce44c800282e3246c001416f8616000a0b6c2b7000505ae1598002825304a4001415f82be000a0b4c2ef00050596100800282c70874001415d9052000a0aac81f000505464b880028293254c00141459f96000a09bcebf000504ae31f800282432674001411f9db6000a087cfd7000503d6b24800281e7592c00140eb9002000a073d4d10005037e998800281a3151400140cd8a8e000a065c549000502fe0b68002816b120400140b188f6000a056c473000502ae2ad8002813b1564001409b8a4e000a04ac103239102462a185411c5d021610485d480a71714055403f82de000a01dc44f0b6e0262019c16b0005009e013905d20d1009e0a0813f2235008e2038084804308f42ff401da69a09fa001c0030135005e1af8164800b0c741a440038196009c00e800505ca000c07980210c1e17e40008efb0656126c1fe82430cfe21b417f864900461c6414e84ad01ea48e43ca888b0f42005c3a081e71fde18ac9b98656804703cc29280170121001600180f30042183c00e85f9004e0b9c19485250076001438c86990e7a21e4441922d0eee51440194005803a00042fc886d0cfe00842e480230052167c0024033802e16243688fe50c45008e000801d0bf219fc1738021002e1b743a081330046096ca3c92870452042414f4023803a005c3a086c5007603cc29280010bf219fc32482e711ee10dc19c9017030a03340ff8c25013a1b4413185ae800700843078023000600cc04a801d05be00842fc800105ee258412d867f10da06d415a87190dca19b2019c003003a17e40008571021e05ec52d4003803a02c412e801d05be00cc01f8f95000500fe00b832b02e100ce12e801d0ac60b7c010860f002e008c0ca800305ea0c54195831f0c3e10bc29296110e75000e12e801d0042183c00180170046534c18f80330f3648e405f879280670d5c95b82b8804300740009328803b00ec01f8017003a0f2c35481f100421e8409b4021802e0f2c39b802701e61e5443d850d24a2251c04b85890c1e0cac01082132832079400080b48043047c0c8401d807e009c0798017003a184431584a9068e529c44587950042188c286809700660bec0688001007e03cc013801d002e18ac1a384a90c22529c445887b0042188c01989470c1e0cac3ca850d012e037c1094033802e047c2b74021802e014a00ec03f01e6008400b801d004d00861a6803f004e03cc1948525004203ac08f888b0f4202b4a888fef04321924090860f10aa3e844a380e7006621e4441902700110486000867c823f0ca419587230f2a21ec286894703ea1efc12a82e1109903ae2a787d30af902b63d08ea91fca005c0564021807e03cc010802706560004a2b94b70c66037e0f280b5855219f2010c027002e037ca2b80b5004210143e9849881bf037c3e986db10ca153a05dc6510c9a21a201fc017004600ec01382f70242009c01f82d5065600ec12e82f7002e213444580bb06f606ba05dc027007e097419582d5007621343d082f7002e11341e5403f807e008c01d8827007e00ec00b8023004e0bdc05d84630c2203ac92840bb8046047c013403f8046009c17b80bb0076005c311803f0b11048623182790dea101429c411f85ee02ec01fc405007d041e18e834106d64ef43fc84e91f1d03ae92b81ae81970d9401340c583aa4a1407440b185b21b7c356871a815f07843c088110db1009e0b8801782d2005c00987df0162031401380f3065202ba062c01303f21392058c02701e60ca400b80130fbe222c44987950ffe48e41b5879a815f005c00981f2802f005c04d4021804218aa04ec58912121aa204cc18f035501be2d08a9c80cb085c0c48103212501660a88154800b0b9c14d4001890a11f4000848308c200ec002809d01e6016403282cb0ad61b8429f832700de145c0ae8169015d01be350801312b218c2032c46109060004242809d01e601bc0328013090a027407984610906000423e8059007602640c885510ade14fc4ac4099881a121404e80f30a4211843a38881102a076a032c00502d20192037c53500de15b2032c485013a03cc2308483000211f401d809900c9027600284850076008c23e846105ee009c04e82790a721b9c37a822d08c5027623e84850076001417b8027013a0b2c3708631080a145a04ec461000211f4242803b000a0bdc0138065090602663a38879110e077c037c06f014210a2032c1910ad615b42b7822d0dfd016628d80990af90016242803b00020014009805901e60b74032813b0afa02742b74065890a00ec002801300b2000407982dd00ca11f42418461013202bc04e81450bb902be242847d0906118401c80b10c61027630680ca81331a4c05886cc80cb026428c851b281a12a2002c4850076008c23e8001090611840028065004e027429080af0c321d1c43c8881110e20540ef806f29aa13c41018518815f06442b686ff080a15ba032c4850002008c01d800508fa120c23080eb00ca031409d406580ca1d1c03780ae81d70b2c28b856b0bba1b84125823480cb148430c8064815f495c0ef400584f214e42ba85eb0dea05240028462813b0b2c28b856b0bba1b84002863080cb0b7439d8881110a20543ff94d509e2019428c4059890a120c26c847d05ee1214011809d00260004241816300b2) (q (ReplayFast.packedGroup 6 0xe94a168565001603a2007c001001e266c008810102e6003c4cd82a3006600442b283a5033a033c00a400f80220004074859b040e034c019803f002e003c1d2804f10b2067400e811f003204dc03c817f101a35fc7268bdd1c9607ec367401d80f205fc723401ba29a45948aa90691eca062c8b8400f81d2166c1d1808d001e21640d7818902ae415409e9062802f000407480d10022000c9674015806600fc00080c30035004e2e08603259a00a4066810f0006522a008c013002a00442e280170546007200bc0170025004600a80110002016406b90ff02a643e200ac013002200040818189002a0164a159048803701e401e8e591cb6023c6c1401582ae040c009801101ae4e8c87b40138022000407c80130206050c06b90fa8027000407c801101ae083a008c0150166000400d80f901ca007408181890472004c0bf800101f201642e280210e0a4d94830818d0e261c5484a80650d0a004200ec013000203e402c85c50042039400e93650f321c4c0b593610781007600080f900b250e4021401b802e008c00e800102ce028c00d813d032607248c1802d033600949dd9166805b005400091ed26a603743db849304190096000801d032607248c180150146087c030819b241e16f406e81a9041a1edc9569482804701049788001003a005c0518015004647b49a981930f6e03740e492ad041a51748c140238002007400b80150146087c0cd9167032603740e4820d2306022c01b80bd2905007600b814302060054000816700da0374868808b023a4af48fc401780024e8c00b40158002005400e80230206050c8cb81cf2319008e000801d232a066c8cc81cf231d007600e9195004a41ba00ec103031241aa00ac001002a071c94b8166803744b40cd913c802b000407c81c50319004e00a80010026006c02c8017839e0252009c0130312040c06e800100b2005c03b93611142418200bd2a70029004e00b80dd002605cc00080dd00b258e400a4013802a000402c85c5002621dcb0993610085005e000801b0262005c8698153219d006e0008015032a006c072801327cd005e0008015032a006c07281c7002d006e00a800101ae016400988f0802f000400a807901ca005c8ca90f9003600d48c181cb2746025200dc21f00c200040e6918303ee1eac3c391ef0cde47c200bc0150002005c0e69182802f00dc00a800103ee520c2ca87af0f621f44957824f072a0a0c212866f0409005600080f902ce01b400092bd0cfd004e0008033002a030c2e285f90bde006c00992ed002e01e4085803918ce34b472e8dff0e46080c02b8be319aa0dd40918028802717e400080c30025006e2fc803f03a1005600080c30e1e50e40b5401380f2042c0d5400ba52e4f740ea400181c202c400080b50046004c958821101c60274967839f074223642b2800b254a052c03c842c802702d405380230036004c32480e10162000405a846107520fdc9f082c5257a034400a8033013a4b640268669274a3dac094801d04621bf401682fb02f212bc3ae404d8002004c05880b5257a00cc03b83f7252e51ac1d480230036192401f80e108c2086411284c324a600b4118801d26c209fc83e81cb0e2a0b9440191412176161c88e402d89b608bc0f5840d0a82116440e879525fa10b2011c0130162000405a808526fe4a6c1af8163005a4ea43218eab105e230417c802328d6597a016c0b501620004009808526fe4a6c1af800d024e48f42d0802d0047038c011402da52e01c200dc0b5000200fc11f802d007e00046bb80b109b61034009864908c200cc5868503185a013402981650b42166c2d280c10035014e01680130162000405a925f073d00b607180b5005a05d4026c03f000235dc05884db081a004c324846100662c342818c2d01b6150407080b507524a5c2e5812908b2089494d881d24a61e54746813a805b000401f80b5047d00762e08020803702c400080b5025a112c7e981e90295004e00980b500364a5c07182148037043406d8245000202d400d4013800202d400985e92919006e03c8c648027000405a802100260334977801b003e02d401f800102fe017a009c0e3047a004c00080b5004200fc058803301b60074016805304fe082c0bb939f01da4d84026809280a702c405a9439073e05d2016c0b5000202c401f803301b6007426d871305ca07142d592cf0212200c0168111287206443bd8467062e148c0a7879300f248b47f78e5a805b02c400084db01c202d4260907d101a4a9c02a81a3005a44cc0128080805b02843c3401d847a136cb1c801d05be0b940e28125026616ac029808d0322119c4eb802c80a7014c040817f027e03f4637405382fe00b200ec175034a0e8c42c827e802708f405a8053002602c407180db048a07140d68175034a00741d141918322054c11941b1863e2eac4328d6a835f4ec402141ab806600fc01c8d851cbe023c72e4101a59e0e7c22583a10aca040407441958136111427f80aa832308cc012909e82cf06440a18166832306440ab810323c906460c891ec8327472c0cd91d68323054c901416782ce066c8f1418f9c7a1b0c59d418d848e040c0c4907e830b2a2ca044095830a055c04a4185a396054c8e841318262055c08191b0826346e40a991b2800704c4001418383a6000a06ac0d5000501ae035800282f7) (ReplayFast.packedGroup 6 0x2cc064400b81ba034c3c690a0800f001c0009168800f118401891630016007400388fd07e2009c4f08903039603bc00d400788c2001c074916522d6035c38890e4800f45ac00e803122c60fcc834800b08c2009c0278903000e45c485f85850e1a00ac0cf804110a645544128075037a02ac21192b522d9007601d800b0062458c47e892920d2056c8b2400b8062458c00e8047001645940ad810520d1002e023801d0062002c8b14047803a00ee0a1916a803b106c0189163009600748b5803b20d20c448b285b1008e035c872404780c6011a01dc41b009600748b5846100fa03a4943915500b600ec85f802b00fe1dfc41281bc807701f40038141223500760189163020a41a41f8916500ba05c406580cd08c2106c01d916f003a3e7406990e508a200e40c7404788a20262018c0310006037485f804707f204bc8b540478062037485f80d721ca061c8b24031a2b641a401881990712118407c802713c2072c8a68e970b2a42fc06990e51ede1332003c0010bae03e48349169028e001c8aa8047009611049b0810925164fc44f591730cee1c2c02c8e6a808f16cc834814701a6240c87291710e1a161480c884f0cd63a448ad400781f2011c03a8007015605c495a84e10212278416b8ed301890156587811900bd011667e8d85161e25b418f402180420112012c003007e00940308065007a0bcc02a40658002030c26a8b0880c300fc0328061063d0196032802186820082032c00300522dac030c1390049015601480010186132c5ab402580aa000c014803f161e0094010405fabbe36941368b0e806f113c0d3403580be00dc3b8803480bf00f46bf8e4b1c9a291408a8e4880b313542658e5680af363401b8e46801f0c7c007803d1afe36141378d88801f15ec93687931b1e48b4007405386520c6c18f404d9f3a05c2025c0ad0136005a020c5b300b64064259807e8073014c000800300520104061804b0e0a0134711944b198200e411b80bf104600f43e98d188073014c000800300520104061804b009a388c0478033007101360298001000600a402080c3009600fc1798e9c8097137c7124041800600a4029804100b238ba020c041000200fc02581690196000c014805314960132020c001007e012c0b480cb01ce015c00180291ae637b45e8804110e1012e001802900a600fc019804a80af00fc02b40598992389202bc00101d6032c001809b002e015c1cc802900a6012caf3815c80af000c014800100a600cc01f8057013603d400b862f0095015e000803f0066000c014816d00a6015c06880c31d3a010418d89c906d600e45518e2480af015c01f8033000600a40298d731bda0104025887101ce2f4202bc4d500a7014c02ac0230005014e029803f1af1014e0298e41005201e4710405386ca38841798d788097012c5118e2f1ae638b408a8b368097012c026cd7d04de2c12025c04b1c863d6c5a0404b84de029418e8b3e80830cfc20a403792f2272201ace7316a6363c1a689c8805f48b444387c12a22364a016ce5b13923682014c5fb09060334019815d026e04ac055822700de4ad4128819d01c9008e241802302a2055400f85f713b23d2495a8f068047008c16f89d926be167c03540238906008c2fb89d9005216841134029883e00cc4ec81730152010499b4023805202a401b86c513b200cc20f860f0c9200bc2978023144e00b40298a270a1a1e4c91680351a764ba45ab403589961f0401e402d820e1d54445805500ae1e544c240238906107c32489d90c1e00cc01f80a9063e00d40168022806b2c4c6808d890a7a364a017c03313b217dc24180eb005e00d406e811a806f00cc4c48699005200dc02680a913b2107c3078649020e0c6c025805480af098c02140559a72132c697403793121a640148037009b02a401f89d9063e183c94f403793121a6401480a913b2183c01b87a1253e2dacb0c8e74806f1e5494f857b1cc100a604b8029006600d6054803f08d2107c3248035008200dc18f804d00a739d42658e60809b0c6c025c04b1fca098c3d0879525f2392a025c04316a900de2348041006a107c32489d90c1e00fc0548037020e00b60168043161100b62a18263005900de2348041007e149401b8d930996362201bca2708d2010401a8037008b2d5c021c4cb0079010624185f702de2764428816b269a0e9c1134037806e02444ac8e4c806f17dc0b7811701e20c744ec860f0906107cb0c874b0f4221ec39e869913123f2466c869506620e444a640358906107c32489d90c1e00fc0548035004634045808a27006e34ec3a58d30806f276424188511a6205ac69280ff02221504b224023820e2bc41a68543006e48b4443838102b2248c0118cf6806f1e4c4218cf4806b0c7c57f8d4d144e0c6c01a879325f234ba01ac543245a221c1c081591246008c69c402f8152276420f81971e164cdc381859f131100a60448028805b0c7c5848d7f12b233da014c0970bee120c07480e5083e00a4039817327e100a62fb848301d203e405489d9083e1d5c78588d0804b0cfc4e0402382221b140b54021939200f200ec5c126f100662658e58802f03440554015a3060046017858f0f5a0922005c59b03024a9a001c001002204040058011008a000406e800324923e72007cda507022c3a005c0110002003c072804b288e))) (q (ReplayFast.packedGroup 5 0x132c007803f0002004c6c6801f021e367418f926d1b05004e0078011007e00046bb8d8d1b42150400b834d105e360c18f80ff24da2564b228d9d19f604440e0400f800e004419f84db127216ac00a92fd1d1a004c3fc8be1001a04d4007401586ee0042009d6170023004c00a8033007a004497e87950ff2147c07f8a3914622bf40908b64802b00540088033007a147c0038001001a004c26d948705d6043c5b2401380660092008c033007e00945864007807e00cc0088013160e004401f8019063e14c40034013802200fc00c831f000e183c009808710a9004e0098011007e000c01480230036364c26a8da48037000c0118013002200fc00c831f069a006c3ad8d848037004c008803f00320c7c936826f1afd0066001804b000e18bc008803f1b1a001c3178011007e0afa008c007000200443178019018600fc019801b00ad0066000810e8023000c0a48013000e183c008831b007e00cc02b8f7900321b3c5b2401180260c6c01f80330006008c0088020801f272472c400780060004026800701e6003c01580ff003a147c04b814d0f26221c91680d301ba000c1cb803f006600045868da107023f947f78d8d19f604440c282d12a22009c024401d8006000400e402b807e003c0038d82804f034400180dd086605840db807a803b0e641cb817a801f00cc00d8007013600fc0008145001e015a00dc31b1ef2010a007c0070066003c01e82f316c9003e068831b000603cc1cc8007007e000419f8e8f005a27243fb8543281a1bb444e892b1a561b1413b80ed0222003c26040158066116a007c003076e29cc45840078002001c54381690026001c01f8053000628a404b8023005200cc0128011001d004e0258002800f057c00183f107fe000400340119ef200d2005c33f1ef2269a003c00b01d2020c2cd8003000e47648e092070036072c02e8014800f04fc0038083004e04fc003814101d2020c2cd8003038a0074893913b2246017410d85bf0026183c00881fd223e114402890dd01be034c0558f9d140500769e180828027451400991428037000c8ec9213038a072c009919d2772093490a400b81d2020c2cd8003214e428400d801d001642b400990af0b6e113c0e180368037000c00380670946006c0dd93150341002e00180e90106428400e800b20e20714013d3c30719002e85090a70b7e01a40dc81fd101e002c4129047084606f200ec0330006127c250813310b242c415282c7057641c41c685bf02fa1e3406c40138cde004a00dc1830066007400d802516a100760c18003007e00cc003823b0112009c4f082d70211006e003813f00161504001808901ca) (q (ReplayFast.packedGroup 4 0x1c01f80330002002429987731392585c29186b91cba397c52c87f71462027c2a18d6104ea001407b80c9016e00e2004c00100260044006837700290006009831b00220cfc0078007000627247bc8001001a035400588711bf1000600380110026585c3fb922d00023fbc089833f13920c6c001800f00521fe406381150f2a1dbc70080fb0a461ae41da80088003004400980072c2e1fe418d8f79067e2724001800f005200047268e03018621c449c8e6117ca04d466c40158026000c0078023000e4bf45f18e8d1bfd004e001800f005200fc0098015002e13546c94017802a004c001800f00520044003803f00020d341378d65002e0c7c0068ba51d1a1e4c017864918f9005e009803f000e004400a826f1aca1f4c67b800f10ca512c5d28c9d002e02bc6144017801e00442028038802b004c001800f004600a40088007007e00cc6b589b71b4a363c291834d0232590c1c080550d86328c3d087a7001a0cc43ca887b11220c7c92d88432466251c4308c2f0b161a1405d40138006003c01180290022001c01f80330002030c18f80131b4a06c46c280390172210c3e58044802700fc000800f0006030c18f802924da36240038011007e000400780c3063e512c93687d31d3a358c64d8cf5080a219461380af1745003e007803f1b06) (ReplayFast.packedGroup 0 0x88013067e000c00780230052)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36391 : (runProg 6 (evenMask 217) (s36391,get4 s36391 0) p36391).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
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
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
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
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [14] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4225 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4393 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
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
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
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
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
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
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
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
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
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
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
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
  have Z6171 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6215 := (m.poolC false [9, 53] [60] 0 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h14 h28 h44 h56 h64 h72 h76 h80 h84 h88 h103 h106 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u108 := (R u44 Z2242 44)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s36391 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3620,Z6612,(R u1 Z3 1)⟩,⟨Z1117,Z4602,(R (R Z7768 u64 64) u128 128),Z1117⟩,⟨(R Z1865 u108 108),Z5507,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u49 Z2682 49),(R Z5800 u106 106),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u84 (R u72 Z173 72) 84),Z3877,(R Z6830 u28 28),(R u84 (R u72 Z173 72) 84)⟩,⟨Z1341,Z4690,Z1341,Z1341⟩,⟨(R u72 Z2074 72),(R Z5583 u56 56),(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨(R (R Z2892 u88 88) u128 128),Z5868,(R (R Z2892 u88 88) u128 128),(R (R Z2892 u88 88) u128 128)⟩⟩,⟨⟨(R u12 Z475 12),(R Z4342 u106 106),Z7139,(R u12 Z475 12)⟩,⟨(R u93 Z1490 93),Z5257,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2320 109),Z5662,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3050,Z6146,Z3050,Z3050⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4487 u106 106),(R (R Z7538 u64 64) u128 128),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5433,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2521 113),(R Z5733 u106 106),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3357,Z6390,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3689,Z6676,(R u65 Z30 65)⟩,⟨Z1155,(R (R Z4624 u103 103) u106 106),Z1155,Z1155⟩,⟨Z1937,Z5531,Z1937,Z1937⟩,⟨Z2764,(R (R Z5820 u103 103) u106 106),Z2764,Z2764⟩⟩,⟨⟨(R u14 Z267 14),Z4199,(R (R Z6855 u64 64) u128 128),(R u14 Z267 14)⟩,⟨Z1358,(R Z4714 u56 56),Z1358,Z1358⟩,⟨(R u44 Z2197 44),(R Z5604 u56 56),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z2962,Z5998,Z2962,Z2962⟩⟩,⟨⟨Z550,Z4381,(R Z7216 u28 28),Z550⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5274,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u45 Z2337 45),(R Z5684 u103 103),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R (R Z3104 u108 108) u128 128),(R Z6187 u88 88),(R (R Z3104 u108 108) u128 128),(R (R Z3104 u108 108) u128 128)⟩⟩,⟨⟨Z936,(R Z4523 u103 103),(R (R Z7629 u64 64) u128 128),Z936⟩,⟨(R Z1760 u106 106),Z5454,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2554 113),(R Z5749 u56 56),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3462,(R Z6454 u88 88),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3759,(R (R Z6712 u64 64) u128 128),(R u65 Z63 65)⟩,⟨(R Z1195 u88 88),(R Z4647 u103 103),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1969,Z5549,Z1969,Z1969⟩,⟨Z2783,(R Z5836 u103 103),Z2783,Z2783⟩⟩,⟨⟨(R u72 Z328 72),(R Z4226 u106 106),(R Z6948 u28 28),(R u72 Z328 72)⟩,⟨Z1402,Z5217,Z1402,Z1402⟩,⟨(R Z2239 u108 108),(R (R Z5625 u103 103) u106 106),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R Z2997 u106 106),Z6050,(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R u44 (R u12 Z580 12) 44),(R Z4408 u56 56),Z7284,(R u44 (R u12 Z580 12) 44)⟩,⟨(R u29 Z1557 29),(R Z5291 u103 103),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2397 45),Z5700,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨(R Z3205 u128 128),Z6228,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u84 Z1019 84),Z4551,(R (R (R Z7666 u64 64) u88 88) u128 128),(R u84 Z1019 84)⟩,⟨Z1815,(R Z5473 u103 103),Z1815,Z1815⟩,⟨(R u113 Z2602 113),(R Z5767 u103 103),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3527,(R Z6522 u28 28),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3823,Z6769,(R u1 Z100 1)⟩,⟨(R u93 Z1287 93),(R Z4666 u106 106),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2030,(R Z5566 u106 106),Z2030,Z2030⟩,⟨Z2831,(R Z5852 u106 106),Z2831,Z2831⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z4248,(R Z7056 u88 88),(R u80 (R u72 Z394 72) 80)⟩,⟨(R u84 Z1450 84),Z5237,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u44 Z2259 44),Z5641,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3030,Z6094,Z3030,Z3030⟩⟩,⟨⟨(R u80 Z756 80),Z4446,(R (R (R Z7352 u28 28) u64 64) u128 128),(R u80 Z756 80)⟩,⟨(R u93 Z1595 93),(R Z5307 u56 56),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2497 49),(R Z5717 u103 103),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3263,Z6288,Z3263,Z3263⟩⟩,⟨⟨(R u93 Z1070 93),Z4578,(R (R (R Z7732 u28 28) u64 64) u128 128),(R u93 Z1070 93)⟩,⟨(R u44 Z1832 44),(R (R Z5490 u56 56) u106 106),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R (R Z2653 u20 20) u56 56),(R Z5783 u56 56),(R (R Z2653 u20 20) u56 56),(R (R Z2653 u20 20) u56 56)⟩,⟨Z3570,(R (R Z6566 u64 64) u128 128),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3639,Z6620,(R u1 Z18 1)⟩,⟨Z1139,(R Z4607 u56 56),Z7782,Z1139⟩,⟨(R Z1869 u108 108),Z5515,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u113 Z2719 113),Z5808,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u84 (R u72 Z186 72) 84),Z3881,(R (R (R Z6838 u28 28) u64 64) u128 128),(R u84 (R u72 Z186 72) 84)⟩,⟨Z1345,(R Z4696 u56 56),Z1345,Z1345⟩,⟨Z2107,Z5587,Z2107,Z2107⟩,⟨(R u49 Z2902 49),Z5872,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u106 106),Z4351,(R (R Z7166 u64 64) u128 128),(R (R (R Z508 u76 76) u78 78) u106 106)⟩,⟨(R u93 Z1494 93),Z5262,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2324 109),Z5667,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u44 Z3055 44),Z6156,(R u44 Z3055 44),(R u44 Z3055 44)⟩⟩,⟨⟨(R Z906 u20 20),Z4496,(R Z7570 u88 88),(R Z906 u20 20)⟩,⟨Z1712,(R Z5439 u56 56),Z1712,Z1712⟩,⟨(R u49 Z2526 49),(R Z5737 u106 106),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3380,(R Z6402 u88 88),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z35,Z3704,(R (R Z6688 u64 64) u128 128),Z35⟩,⟨Z1165,(R Z4628 u103 103),Z1165,Z1165⟩,⟨Z1947,Z5536,Z1947,Z1947⟩,⟨Z2771,(R (R Z5824 u56 56) u103 103),Z2771,Z2771⟩⟩,⟨⟨(R u72 Z285 72),Z4207,Z6869,(R u72 Z285 72)⟩,⟨Z1376,Z4722,Z1376,Z1376⟩,⟨Z2205,Z5608,Z2205,Z2205⟩,⟨Z2970,Z6014,Z2970,Z2970⟩⟩,⟨⟨Z556,Z4386,(R (R (R Z7247 u28 28) u64 64) u128 128),Z556⟩,⟨(R u29 (R u14 Z1510 14) 29),(R Z5278 u106 106),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u109 Z2358 109),(R Z5688 u106 106),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z6196,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R Z959 u20 20),(R Z4528 u106 106),(R (R Z7639 u28 28) u88 88),(R Z959 u20 20)⟩,⟨Z1765,(R Z5460 u56 56),Z1765,Z1765⟩,⟨(R u113 Z2558 113),(R Z5753 u103 103),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3467,(R Z6470 u88 88),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3765,Z6738,(R u65 Z67 65)⟩,⟨(R Z1199 u88 88),(R Z4651 u106 106),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1974,Z5554,Z1974,Z1974⟩,⟨Z2787,(R Z5840 u106 106),Z2787,Z2787⟩⟩,⟨⟨(R u72 Z334 72),Z4231,(R (R (R Z6981 u64 64) u88 88) u128 128),(R u72 Z334 72)⟩,⟨Z1407,Z5223,Z1407,Z1407⟩,⟨(R u44 Z2245 44),(R Z5629 u103 103),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3005,Z6062,Z3005,Z3005⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4418,(R Z7308 u88 88),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1567 29),(R Z5295 u106 106),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2412 109),Z5705,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3209,(R Z6246 u88 88),Z3209,Z3209⟩⟩,⟨⟨(R u84 Z1029 84),Z4556,(R Z7688 u28 28),(R u84 Z1029 84)⟩,⟨(R u44 Z1820 44),Z5478,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u113 Z2612 113),(R Z5771 u106 106),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3540,Z6534,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3847,(R (R Z6778 u64 64) u128 128),(R u1 Z104 1)⟩,⟨Z1304,(R Z4670 u106 106),Z1304,Z1304⟩,⟨Z2041,(R Z5570 u106 106),Z2041,Z2041⟩,⟨(R Z2837 u103 103),Z5856,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R u65 Z434 65),Z4313,Z7099,(R u65 Z434 65)⟩,⟨(R Z1462 u76 76),Z5242,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u45 Z2297 45),Z5646,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3034,Z6102,Z3034,Z3034⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z4452,(R (R Z7376 u64 64) u128 128),(R u80 (R u72 Z811 72) 80)⟩,⟨(R (R Z1628 u28 28) u64 64),Z5311,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u113 Z2508 113),(R Z5721 u56 56),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3320,Z6350,Z3320,Z3320⟩⟩,⟨⟨(R u93 Z1083 93),Z4583,Z7737,(R u93 Z1083 93)⟩,⟨(R u44 Z1836 44),(R Z5495 u56 56),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u84 Z2663 84),Z5788,(R u84 Z2663 84),(R u84 Z2663 84)⟩,⟨Z3578,Z6578,Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3649,Z6654,(R u65 Z22 65)⟩,⟨(R Z1144 u88 88),Z4612,(R (R Z7807 u64 64) u128 128),(R Z1144 u88 88)⟩,⟨(R u45 Z1886 45),Z5521,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨Z2742,(R Z5812 u56 56),Z2742,Z2742⟩⟩,⟨⟨(R u65 Z227 65),Z3885,Z6844,(R u65 Z227 65)⟩,⟨Z1349,Z4702,Z1349,Z1349⟩,⟨Z2146,Z5593,Z2146,Z2146⟩,⟨(R u113 Z2927 113),Z5954,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z512,Z4358,Z7178,Z512⟩,⟨(R u93 Z1498 93),Z5266,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2329,(R Z5673 u106 106),Z2329,Z2329⟩,⟨Z3082,(R (R Z6166 u64 64) u128 128),Z3082,Z3082⟩⟩,⟨⟨(R u84 Z922 84),Z4507,(R Z7585 u28 28),(R u84 Z922 84)⟩,⟨Z1735,Z5443,Z1735,Z1735⟩,⟨(R u49 Z2530 49),Z5741,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3434,Z6418,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3733,Z6696,(R u1 Z39 1)⟩,⟨Z1172,(R (R Z4636 u56 56) u103 103),Z1172,Z1172⟩,⟨Z1956,Z5540,Z1956,Z1956⟩,⟨Z2775,(R (R Z5828 u56 56) u103 103),Z2775,Z2775⟩⟩,⟨⟨(R Z298 u78 78),Z4212,(R (R Z6883 u64 64) u128 128),(R Z298 u78 78)⟩,⟨(R Z1383 u28 28),Z4731,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2230,(R Z5613 u56 56),Z2230,Z2230⟩,⟨Z2983,Z6030,Z2983,Z2983⟩⟩,⟨⟨(R Z560 u76 76),(R Z4393 u106 106),Z7252,(R Z560 u76 76)⟩,⟨(R u93 Z1531 93),Z5283,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2383 45),(R Z5692 u106 106),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6210,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u84 Z969 84),Z4535,(R Z7643 u88 88),(R u84 Z969 84)⟩,⟨Z1788,(R Z5465 u103 103),Z1788,Z1788⟩,⟨(R u49 Z2578 49),Z5759,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3495,(R (R (R Z6490 u64 64) u88 88) u128 128),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3794,Z6751,(R u65 Z71 65)⟩,⟨(R (R (R Z1226 u8 8) u20 20) u56 56),(R Z4656 u106 106),(R (R (R Z1226 u8 8) u20 20) u56 56),(R (R (R Z1226 u8 8) u20 20) u56 56)⟩,⟨Z1984,Z5558,Z1984,Z1984⟩,⟨Z2805,(R Z5844 u106 106),Z2805,Z2805⟩⟩,⟨⟨(R u72 Z380 72),(R Z4238 u56 56),Z6995,(R u72 Z380 72)⟩,⟨Z1411,(R Z5228 u106 106),Z1411,Z1411⟩,⟨(R u44 (R u12 Z2249 12) 44),(R Z5633 u106 106),(R u44 (R u12 Z2249 12) 44),(R u44 (R u12 Z2249 12) 44)⟩,⟨Z3012,Z6072,Z3012,Z3012⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z4430,Z7323,(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u93 Z1581 93),(R Z5299 u56 56),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2435,(R Z5709 u103 103),Z2435,Z2435⟩,⟨(R Z3234 u64 64),Z6258,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R (R u84 Z1036 84) u88 88),(R Z4561 u106 106),(R Z7697 u28 28),(R (R u84 Z1036 84) u88 88)⟩,⟨Z1824,(R Z5482 u103 103),Z1824,Z1824⟩,⟨(R u113 Z2616 113),(R Z5775 u56 56),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3547,Z6546,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3857,(R (R Z6817 u64 64) u128 128),(R u65 Z126 65)⟩,⟨Z1327,Z4676,Z1327,Z1327⟩,⟨(R (R Z2056 u8 8) u56 56),Z5574,(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨Z2869,Z5860,Z2869,Z2869⟩⟩,⟨⟨(R u65 Z447 65),Z4322,(R (R (R Z7117 u64 64) u88 88) u128 128),(R u65 Z447 65)⟩,⟨(R u29 Z1477 29),Z5247,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 (R Z2312 u13 13) 45),Z5652,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z3041,(R Z6122 u88 88),Z3041,Z3041⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),Z4466,(R (R Z7396 u64 64) u128 128),(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),Z5422,(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2512 113),(R (R Z5725 u103 103) u106 106),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3327,(R Z6360 u28 28),Z3327,Z3327⟩⟩,⟨⟨Z1096,Z4588,Z7744,Z1096⟩,⟨Z1847,(R Z5499 u56 56),Z1847,Z1847⟩,⟨Z2668,(R (R Z5792 u56 56) u103 103),Z2668,Z2668⟩,⟨Z3595,Z6588,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3679,Z6666,(R u65 Z26 65)⟩,⟨Z1148,Z4618,Z1148,Z1148⟩,⟨(R Z1920 u103 103),Z5526,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2754,Z5816,Z2754,Z2754⟩⟩,⟨⟨(R u14 Z255 14),Z3963,Z6848,(R u14 Z255 14)⟩,⟨Z1354,Z4707,Z1354,Z1354⟩,⟨(R u44 Z2152 44),Z5598,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2946,(R Z5982 u88 88),Z2946,Z2946⟩⟩,⟨⟨(R u12 Z519 12),Z4370,Z7185,(R u12 Z519 12)⟩,⟨(R u29 Z1502 29),(R Z5270 u106 106),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R (R Z5680 u103 103) u106 106),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨(R Z3100 u128 128),Z6178,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z926,Z4515,Z7606,Z926⟩,⟨Z1751,Z5449,Z1751,Z1751⟩,⟨(R u113 Z2550 113),Z5745,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3455,Z6438,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3739,Z6704,(R u1 Z43 1)⟩,⟨Z1190,(R Z4640 u103 103),Z1190,Z1190⟩,⟨Z1963,Z5545,Z1963,Z1963⟩,⟨Z2779,(R (R Z5832 u56 56) u103 103),Z2779,Z2779⟩⟩,⟨⟨Z318,Z4218,Z6907,Z318⟩,⟨Z1395,Z5213,Z1395,Z1395⟩,⟨Z2235,(R Z5618 u106 106),Z2235,Z2235⟩,⟨(R Z2993 u106 106),Z6038,(R Z2993 u106 106),(R Z2993 u106 106)⟩⟩,⟨⟨Z564,Z4402,Z7259,Z564⟩,⟨Z1553,(R Z5287 u103 103),Z1553,Z1553⟩,⟨(R u45 Z2393 45),Z5696,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R Z3181 u64 64),Z6218,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z980,Z4542,(R Z7652 u88 88),Z980⟩,⟨Z1811,(R Z5469 u56 56),Z1811,Z1811⟩,⟨(R u49 Z2588 49),(R Z5763 u103 103),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3501,(R Z6502 u28 28),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3811,Z6758,(R u1 Z90 1)⟩,⟨(R u29 Z1267 29),(R Z4661 u106 106),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1998,(R (R Z5562 u56 56) u103 103),Z1998,Z1998⟩,⟨Z2818,(R (R Z5848 u56 56) u106 106),Z2818,Z2818⟩⟩,⟨⟨(R u72 Z386 72),Z4243,Z7037,(R u72 Z386 72)⟩,⟨Z1443,Z5232,Z1443,Z1443⟩,⟨(R u44 Z2254 44),(R Z5637 u106 106),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3023,Z6086,Z3023,Z3023⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R Z4438 u103 103),(R Z7339 u88 88),(R (R Z747 u13 13) u16 16)⟩,⟨(R u93 Z1591 93),(R Z5303 u56 56),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u80 Z2476 80),(R Z5713 u56 56),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨(R Z3258 u128 128),Z6278,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R (R u84 Z1041 84) u88 88),Z4568,(R (R (R Z7711 u28 28) u64 64) u128 128),(R (R u84 Z1041 84) u88 88)⟩,⟨Z1828,(R Z5486 u103 103),Z1828,Z1828⟩,⟨(R Z2649 u56 56),(R Z5779 u56 56),(R Z2649 u56 56),(R Z2649 u56 56)⟩,⟨Z3563,Z6558,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3873,(R Z6821 u88 88),(R u65 Z130 65)⟩,⟨(R Z1333 u28 28),Z4683,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2070,Z5579,Z2070,Z2070⟩,⟨(R (R Z2888 u88 88) u128 128),(R Z5864 u56 56),(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨(R u14 Z466 14),Z4334,Z7129,(R u14 Z466 14)⟩,⟨(R u93 Z1486 93),Z5252,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2316 109),Z5658,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3046,Z6134,Z3046,Z3046⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4474,(R (R Z7501 u28 28) u88 88),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5427 u56 56),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2516 113),(R Z5729 u103 103),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3339,Z6378,Z3339,Z3339⟩⟩,⟨⟨Z1108,(R Z4595 u106 106),Z7755,Z1108⟩,⟨Z1854,(R Z5503 u56 56),Z1854,Z1854⟩,⟨(R u84 Z2672 84),(R Z5796 u106 106),(R u84 Z2672 84),(R u84 Z2672 84)⟩,⟨Z3615,(R (R Z6598 u64 64) u128 128),Z3615,Z3615⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3632,Z6614,(R u1 Z4 1)⟩,⟨Z1119,Z4603,Z7770,Z1119⟩,⟨(R Z1866 u108 108),Z5511,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u113 Z2708 113),(R Z5801 u106 106),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u84 (R u72 Z179 72) 84),Z3878,(R Z6831 u28 28),(R u84 (R u72 Z179 72) 84)⟩,⟨Z1342,Z4692,Z1342,Z1342⟩,⟨(R u72 Z2075 72),Z5584,(R u72 Z2075 72),(R u72 Z2075 72)⟩,⟨Z2893,(R Z5869 u56 56),Z2893,Z2893⟩⟩,⟨⟨(R u14 Z478 14),Z4346,Z7146,(R u14 Z478 14)⟩,⟨(R u93 Z1491 93),Z5258,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2321 109),(R Z5664 u103 103),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3051,Z6150,Z3051,Z3051⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4490,(R (R Z7545 u64 64) u128 128),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5434,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2523 49),(R (R Z5734 u56 56) u106 106),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3359,Z6394,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3690,Z6678,(R u65 Z31 65)⟩,⟨Z1158,(R Z4625 u103 103),Z1158,Z1158⟩,⟨Z1940,Z5532,Z1940,Z1940⟩,⟨Z2768,(R (R Z5821 u103 103) u106 106),Z2768,Z2768⟩⟩,⟨⟨(R Z270 u8 8),Z4202,Z6857,(R Z270 u8 8)⟩,⟨Z1359,(R Z4716 u56 56),Z1359,Z1359⟩,⟨(R u44 Z2198 44),Z5605,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z2964,Z6000,Z2964,Z2964⟩⟩,⟨⟨Z551,Z4382,(R (R Z7226 u64 64) u128 128),Z551⟩,⟨(R u29 Z1507 29),Z5275,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R Z5685 u103 103),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6190 u28 28),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z953,(R Z4524 u103 103),(R (R Z7633 u28 28) u88 88),Z953⟩,⟨Z1761,(R Z5457 u106 106),Z1761,Z1761⟩,⟨(R u113 Z2555 113),Z5750,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3463,(R Z6458 u88 88),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3762,Z6714,(R u65 Z64 65)⟩,⟨(R Z1196 u88 88),(R Z4648 u103 103),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1971,Z5550,Z1971,Z1971⟩,⟨Z2784,(R Z5837 u103 103),Z2784,Z2784⟩⟩,⟨⟨(R u72 Z329 72),(R Z4227 u106 106),(R (R Z6958 u64 64) u128 128),(R u72 Z329 72)⟩,⟨Z1403,(R Z5218 u56 56),Z1403,Z1403⟩,⟨(R Z2240 u108 108),(R Z5626 u103 103),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R Z2998 u106 106),(R Z6054 u88 88),(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z4410,(R (R Z7286 u64 64) u128 128),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u29 Z1564 29),(R Z5292 u106 106),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2398 45),Z5701,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R Z3206 u128 128),(R (R Z6232 u64 64) u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u84 Z1023 84),Z4552,(R (R (R Z7681 u64 64) u88 88) u128 128),(R u84 Z1023 84)⟩,⟨(R Z1817 u103 103),(R Z5474 u106 106),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2603 113),(R Z5768 u106 106),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3528,(R Z6526 u28 28),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3830,Z6770,(R u1 Z101 1)⟩,⟨(R u93 Z1292 93),(R Z4667 u106 106),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2031,(R Z5567 u106 106),Z2031,Z2031⟩,⟨(R Z2834 u103 103),(R Z5853 u56 56),(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z4250,Z7064,(R u80 (R u72 Z397 72) 80)⟩,⟨Z1452,Z5238,Z1452,Z1452⟩,⟨(R u44 (R u12 Z2260 12) 44),(R Z5643 u56 56),(R u44 (R u12 Z2260 12) 44),(R u44 (R u12 Z2260 12) 44)⟩,⟨Z3031,Z6096,Z3031,Z3031⟩⟩,⟨⟨(R u80 Z757 80),Z4448,(R (R Z7361 u64 64) u128 128),(R u80 Z757 80)⟩,⟨Z1604,(R Z5308 u56 56),Z1604,Z1604⟩,⟨(R u49 Z2505 49),(R Z5718 u106 106),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3317,(R (R Z6290 u64 64) u128 128),Z3317,Z3317⟩⟩,⟨⟨(R u93 Z1076 93),Z4579,Z7733,(R u93 Z1076 93)⟩,⟨(R u44 Z1833 44),(R Z5491 u106 106),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R (R Z2654 u20 20) u56 56),(R Z5784 u56 56),(R (R Z2654 u20 20) u56 56),(R (R Z2654 u20 20) u56 56)⟩,⟨Z3572,(R (R Z6568 u64 64) u128 128),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3641,Z6624,(R u65 Z19 65)⟩,⟨Z1140,(R Z4608 u56 56),(R (R Z7786 u64 64) u128 128),Z1140⟩,⟨(R Z1870 u108 108),Z5516,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u113 Z2720 113),Z5809,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3882,Z6839,(R u1 Z195 1)⟩,⟨Z1346,Z4698,Z1346,Z1346⟩,⟨(R u109 Z2121 109),Z5588,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u49 Z2907 49),Z5899,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4352,(R (R Z7169 u64 64) u128 128),(R (R Z509 u76 76) u106 106)⟩,⟨(R u93 Z1495 93),Z5263,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2325 109),(R Z5668 u56 56),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u44 Z3060 44),Z6158,(R u44 Z3060 44),(R u44 Z3060 44)⟩⟩,⟨⟨(R Z907 u20 20),(R Z4498 u56 56),(R (R (R Z7577 u64 64) u88 88) u128 128),(R Z907 u20 20)⟩,⟨Z1723,Z5440,Z1723,Z1723⟩,⟨(R u49 Z2527 49),Z5738,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3382,(R Z6406 u28 28),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3706,Z6690,(R u1 Z36 1)⟩,⟨Z1167,(R Z4631 u103 103),Z1167,Z1167⟩,⟨Z1948,Z5537,Z1948,Z1948⟩,⟨Z2772,(R Z5825 u103 103),Z2772,Z2772⟩⟩,⟨⟨(R u72 Z286 72),Z4208,(R (R Z6873 u64 64) u128 128),(R u72 Z286 72)⟩,⟨Z1380,Z4724,Z1380,Z1380⟩,⟨Z2209,(R Z5610 u106 106),Z2209,Z2209⟩,⟨Z2973,Z6018,Z2973,Z2973⟩⟩,⟨⟨Z557,Z4388,Z7248,Z557⟩,⟨(R u93 Z1527 93),Z5280,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2363 109),(R (R Z5689 u56 56) u106 106),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6198,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z960 u20 20),Z4531,(R (R Z7640 u28 28) u88 88),(R Z960 u20 20)⟩,⟨Z1770,Z5461,Z1770,Z1770⟩,⟨Z2575,(R Z5754 u106 106),Z2575,Z2575⟩,⟨Z3488,(R Z6474 u88 88),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3771,Z6742,(R u65 Z68 65)⟩,⟨Z1203,(R Z4652 u106 106),Z1203,Z1203⟩,⟨Z1975,(R Z5555 u56 56),Z1975,Z1975⟩,⟨Z2801,(R Z5841 u106 106),Z2801,Z2801⟩⟩,⟨⟨Z340,Z4234,(R Z6987 u28 28),Z340⟩,⟨Z1408,Z5225,Z1408,Z1408⟩,⟨(R u44 (R u12 Z2246 12) 44),(R Z5630 u103 103),(R u44 (R u12 Z2246 12) 44),(R u44 (R u12 Z2246 12) 44)⟩,⟨Z3006,Z6066,Z3006,Z3006⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4420,(R Z7309 u28 28),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u29 Z1568 29),(R Z5296 u106 106),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2420 109),Z5706,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3211,(R Z6252 u28 28),Z3211,Z3211⟩⟩,⟨⟨(R u84 Z1030 84),(R Z4558 u103 103),(R Z7689 u28 28),(R u84 Z1030 84)⟩,⟨Z1821,Z5479,Z1821,Z1821⟩,⟨(R u113 Z2613 113),(R Z5772 u106 106),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3542,Z6536,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3848,Z6808,(R u65 Z117 65)⟩,⟨Z1307,(R Z4671 u106 106),Z1307,Z1307⟩,⟨(R Z2052 u8 8),(R Z5571 u106 106),(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨(R Z2838 u103 103),(R Z5857 u56 56),(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R u65 Z440 65),Z4314,(R (R Z7106 u64 64) u128 128),(R u65 Z440 65)⟩,⟨(R u29 Z1468 29),(R Z5243 u56 56),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2299 45),(R Z5647 u56 56),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3035,Z6106,Z3035,Z3035⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),(R Z4454 u56 56),(R (R Z7387 u64 64) u128 128),(R u80 (R u72 Z812 72) 80)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5312,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2509 113),Z5722,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3321,(R Z6354 u88 88),Z3321,Z3321⟩⟩,⟨⟨(R u93 Z1088 93),Z4584,(R (R Z7740 u64 64) u128 128),(R u93 Z1088 93)⟩,⟨Z1837,Z5496,Z1837,Z1837⟩,⟨Z2665,(R (R Z5789 u103 103) u106 106),Z2665,Z2665⟩,⟨Z3589,Z6582,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3651,Z6656,(R u65 Z23 65)⟩,⟨(R Z1145 u88 88),Z4614,(R (R Z7811 u64 64) u128 128),(R Z1145 u88 88)⟩,⟨(R u109 Z1905 109),Z5522,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2743,(R Z5813 u56 56),Z2743,Z2743⟩⟩,⟨⟨(R u65 Z232 65),Z3886,Z6845,(R u65 Z232 65)⟩,⟨Z1350,Z4703,Z1350,Z1350⟩,⟨(R u44 Z2147 44),(R Z5594 u56 56),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u113 Z2933 113),Z5962,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u12 Z513 12),Z4362,Z7179,(R u12 Z513 12)⟩,⟨(R u93 Z1499 93),Z5267,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2330 45),Z5675,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3087,(R (R Z6168 u64 64) u128 128),Z3087,Z3087⟩⟩,⟨⟨(R u84 Z923 84),Z4510,(R (R (R Z7587 u28 28) u64 64) u128 128),(R u84 Z923 84)⟩,⟨Z1736,(R Z5446 u103 103),Z1736,Z1736⟩,⟨(R u49 Z2531 49),Z5742,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3451,Z6426,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3735,(R (R Z6698 u64 64) u128 128),(R u1 Z40 1)⟩,⟨Z1174,(R Z4637 u103 103),Z1174,Z1174⟩,⟨Z1957,Z5541,Z1957,Z1957⟩,⟨Z2776,(R Z5829 u103 103),Z2776,Z2776⟩⟩,⟨⟨Z300,Z4214,Z6901,Z300⟩,⟨(R Z1384 u28 28),Z4732,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨Z2232,Z5615,Z2232,Z2232⟩,⟨Z2985,Z6032,Z2985,Z2985⟩⟩,⟨⟨(R Z561 u76 76),(R Z4394 u106 106),Z7253,(R Z561 u76 76)⟩,⟨(R u93 Z1533 93),Z5284,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2384 45),Z5693,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3158,Z6212,Z3158,Z3158⟩⟩,⟨⟨(R u84 Z970 84),Z4536,(R Z7644 u88 88),(R u84 Z970 84)⟩,⟨Z1789,(R Z5466 u106 106),Z1789,Z1789⟩,⟨(R u49 Z2579 49),Z5760,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3496,(R (R (R Z6492 u64 64) u88 88) u128 128),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z87,Z3795,Z6754,Z87⟩,⟨(R (R (R Z1227 u8 8) u20 20) u56 56),(R (R Z4658 u56 56) u106 106),(R (R (R Z1227 u8 8) u20 20) u56 56),(R (R (R Z1227 u8 8) u20 20) u56 56)⟩,⟨Z1987,(R (R Z5559 u103 103) u106 106),Z1987,Z1987⟩,⟨Z2807,(R Z5845 u106 106),Z2807,Z2807⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R Z4239 u56 56),Z7001,(R u80 (R u72 Z381 72) 80)⟩,⟨Z1412,Z5229,Z1412,Z1412⟩,⟨(R u44 (R u12 Z2251 12) 44),(R (R Z5634 u56 56) u106 106),(R u44 (R u12 Z2251 12) 44),(R u44 (R u12 Z2251 12) 44)⟩,⟨Z3016,Z6078,Z3016,Z3016⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4431,Z7328,(R u14 (R Z696 u13 13) 14)⟩,⟨(R u93 Z1582 93),Z5300,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u44 Z2440 44),(R Z5710 u106 106),(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨(R Z3235 u64 64),Z6260,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R (R u84 Z1037 84) u88 88),(R Z4562 u106 106),(R Z7699 u28 28),(R (R u84 Z1037 84) u88 88)⟩,⟨Z1825,(R Z5483 u103 103),Z1825,Z1825⟩,⟨(R u113 Z2617 113),Z5776,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3550,Z6550,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3861,(R (R Z6818 u28 28) u88 88),(R u65 Z127 65)⟩,⟨(R Z1328 u28 28),(R Z4678 u56 56),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2067,Z5575,Z2067,Z2067⟩,⟨Z2872,Z5861,Z2872,Z2872⟩⟩,⟨⟨Z455,Z4326,(R Z7126 u28 28),Z455⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5248,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u109 Z2313 109),Z5653,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3042,(R Z6126 u28 28),Z3042,Z3042⟩⟩,⟨⟨Z830,Z4468,(R (R Z7397 u64 64) u128 128),Z830⟩,⟨(R u80 Z1638 80),(R Z5423 u103 103),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2513 113),(R Z5726 u103 103),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3328,Z6362,Z3328,Z3328⟩⟩,⟨⟨Z1101,(R Z4590 u103 103),Z7745,Z1101⟩,⟨Z1848,Z5500,Z1848,Z1848⟩,⟨(R u84 Z2669 84),(R Z5793 u103 103),(R u84 Z2669 84),(R u84 Z2669 84)⟩,⟨Z3596,Z6592,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3680,(R (R Z6670 u64 64) u128 128),(R u65 Z27 65)⟩,⟨Z1149,Z4620,Z1149,Z1149⟩,⟨Z1924,Z5527,Z1924,Z1924⟩,⟨(R Z2757 u56 56),(R (R Z5817 u103 103) u106 106),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u14 Z256 14),Z4194,Z6850,(R u14 Z256 14)⟩,⟨Z1355,Z4708,Z1355,Z1355⟩,⟨Z2156,(R Z5601 u106 106),Z2156,Z2156⟩,⟨Z2947,(R Z5986 u28 28),Z2947,Z2947⟩⟩,⟨⟨(R u12 Z522 12),Z4374,(R (R Z7187 u64 64) u128 128),(R u12 Z522 12)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5271,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u45 Z2334 45),(R Z5681 u103 103),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R (R Z3101 u108 108) u128 128),Z6179,(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩,⟨⟨Z927,Z4516,Z7608,Z927⟩,⟨Z1754,(R Z5450 u56 56),Z1754,Z1754⟩,⟨(R u113 Z2551 113),Z5746,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3456,Z6442,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3741,(R (R Z6706 u64 64) u128 128),(R u1 Z44 1)⟩,⟨Z1191,(R Z4642 u103 103),Z1191,Z1191⟩,⟨Z1966,Z5546,Z1966,Z1966⟩,⟨Z2780,(R (R Z5833 u56 56) u103 103),Z2780,Z2780⟩⟩,⟨⟨Z320,Z4220,Z6912,Z320⟩,⟨Z1396,(R Z5214 u103 103),Z1396,Z1396⟩,⟨(R Z2236 u108 108),Z5620,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z2994,Z6040,Z2994,Z2994⟩⟩,⟨⟨(R u12 Z567 12),Z4403,(R (R Z7264 u64 64) u128 128),(R u12 Z567 12)⟩,⟨(R u29 Z1554 29),(R (R Z5288 u56 56) u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2394 45),Z5697,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R Z3182 u64 64),Z6220,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z988,Z4546,(R Z7654 u88 88),Z988⟩,⟨(R Z1812 u103 103),Z5470,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2589 49),(R (R Z5764 u56 56) u103 103),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3505,(R Z6510 u28 28),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3813,Z6760,(R u1 Z91 1)⟩,⟨Z1278,(R Z4662 u106 106),Z1278,Z1278⟩,⟨Z1999,(R Z5563 u103 103),Z1999,Z1999⟩,⟨Z2820,(R (R Z5849 u56 56) u106 106),Z2820,Z2820⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z4244,(R Z7042 u28 28),(R u80 (R u72 Z388 72) 80)⟩,⟨(R u84 Z1444 84),Z5233,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u44 (R u12 Z2255 12) 44),Z5638,(R u44 (R u12 Z2255 12) 44),(R u44 (R u12 Z2255 12) 44)⟩,⟨Z3026,Z6088,Z3026,Z3026⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R Z4442 u106 106),(R (R (R Z7342 u64 64) u88 88) u128 128),(R (R Z748 u13 13) u16 16)⟩,⟨(R u93 Z1592 93),Z5304,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R (R Z2482 u108 108) u128 128),Z5714,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨(R Z3259 u128 128),Z6280,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z1042,Z4572,(R (R (R Z7722 u28 28) u64 64) u128 128),Z1042⟩,⟨(R u44 Z1829 44),(R Z5487 u103 103),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R (R Z2650 u20 20) u56 56),Z5780,(R (R Z2650 u20 20) u56 56),(R (R Z2650 u20 20) u56 56)⟩,⟨Z3564,Z6560,Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z139,Z3874,(R Z6823 u88 88),Z139⟩,⟨Z1335,Z4684,Z1335,Z1335⟩,⟨(R u72 Z2071 72),Z5580,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R Z2889 u88 88),(R Z5865 u56 56),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R u14 (R u12 Z470 12) 14),Z4336,Z7131,(R u14 (R u12 Z470 12) 14)⟩,⟨(R u93 Z1487 93),Z5253,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2317 109),(R Z5659 u56 56),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3047,Z6136,Z3047,Z3047⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4476,(R (R (R Z7511 u64 64) u88 88) u128 128),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5429,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2517 113),(R Z5730 u103 103),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3351,Z6382,Z3351,Z3351⟩⟩,⟨⟨Z1111,(R Z4596 u106 106),(R (R Z7758 u64 64) u128 128),Z1111⟩,⟨Z1856,(R Z5504 u56 56),Z1856,Z1856⟩,⟨(R u84 Z2673 84),(R Z5797 u106 106),(R u84 Z2673 84),(R u84 Z2673 84)⟩,⟨Z3616,(R (R Z6600 u64 64) u128 128),Z3616,Z3616⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3633,Z6616,(R u1 Z8 1)⟩,⟨Z1128,Z4604,Z7771,Z1128⟩,⟨Z1867,Z5512,Z1867,Z1867⟩,⟨(R u113 Z2713 113),(R Z5803 u56 56),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u72 Z180 72),Z3879,(R Z6833 u28 28),(R u72 Z180 72)⟩,⟨Z1343,(R Z4694 u56 56),Z1343,Z1343⟩,⟨(R u72 Z2076 72),Z5585,(R u72 Z2076 72),(R u72 Z2076 72)⟩,⟨(R u49 Z2895 49),(R Z5870 u56 56),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4349,Z7148,(R (R Z506 u76 76) u78 78)⟩,⟨(R u93 Z1492 93),(R Z5260 u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2322 109),(R Z5665 u106 106),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3052,Z6152,Z3052,Z3052⟩⟩,⟨⟨Z883,Z4494,(R (R Z7560 u64 64) u128 128),Z883⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5437,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2524 49),(R Z5735 u106 106),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3373,(R (R Z6398 u64 64) u128 128),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3691,Z6680,(R u65 Z32 65)⟩,⟨Z1160,(R Z4626 u103 103),Z1160,Z1160⟩,⟨Z1943,Z5533,Z1943,Z1943⟩,⟨Z2769,(R (R Z5822 u103 103) u106 106),Z2769,Z2769⟩⟩,⟨⟨(R u72 Z276 72),Z4204,Z6860,(R u72 Z276 72)⟩,⟨Z1360,(R Z4718 u56 56),Z1360,Z1360⟩,⟨(R u44 Z2199 44),Z5606,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z2965,Z6006,Z2965,Z2965⟩⟩,⟨⟨Z554,Z4383,(R (R Z7227 u28 28) u88 88),Z554⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5276,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R Z5686 u103 103),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6191 u28 28),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z954,(R Z4526 u106 106),(R (R Z7635 u28 28) u88 88),Z954⟩,⟨(R Z1762 u106 106),Z5458,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2556 113),Z5751,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3464,(R Z6462 u88 88),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3763,Z6715,(R u65 Z65 65)⟩,⟨(R Z1197 u88 88),(R Z4649 u106 106),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1972,(R Z5551 u103 103),Z1972,Z1972⟩,⟨Z2785,(R Z5838 u106 106),Z2785,Z2785⟩⟩,⟨⟨(R u72 Z331 72),(R Z4228 u106 106),(R Z6960 u28 28),(R u72 Z331 72)⟩,⟨Z1404,Z5219,Z1404,Z1404⟩,⟨Z2241,(R Z5627 u103 103),Z2241,Z2241⟩,⟨Z2999,(R Z6056 u88 88),Z2999,Z2999⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4414,(R (R Z7289 u64 64) u128 128),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1565 29),(R Z5293 u106 106),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2409 109),(R Z5702 u56 56),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R Z3207 u128 128),Z6238,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u84 Z1024 84),Z4553,(R (R (R Z7684 u64 64) u88 88) u128 128),(R u84 Z1024 84)⟩,⟨Z1818,Z5476,Z1818,Z1818⟩,⟨(R u113 Z2604 113),(R Z5769 u106 106),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3531,(R (R (R Z6530 u28 28) u64 64) u128 128),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3842,Z6771,(R u1 Z102 1)⟩,⟨(R u93 Z1293 93),(R Z4668 u106 106),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2032,(R (R Z5568 u56 56) u106 106),Z2032,Z2032⟩,⟨Z2835,Z5854,Z2835,Z2835⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z4251,(R (R Z7067 u64 64) u128 128),(R (R u72 Z402 72) u88 88)⟩,⟨(R u84 Z1454 84),(R Z5240 u106 106),(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨(R u44 (R u12 Z2261 12) 44),Z5644,(R u44 (R u12 Z2261 12) 44),(R u44 (R u12 Z2261 12) 44)⟩,⟨Z3032,(R (R Z6098 u64 64) u128 128),Z3032,Z3032⟩⟩,⟨⟨(R u80 Z758 80),Z4450,(R (R Z7369 u64 64) u128 128),(R u80 Z758 80)⟩,⟨Z1606,(R Z5309 u56 56),Z1606,Z1606⟩,⟨(R u113 Z2506 113),Z5719,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3318,(R (R Z6291 u64 64) u128 128),Z3318,Z3318⟩⟩,⟨⟨(R u93 Z1077 93),Z4580,Z7735,(R u93 Z1077 93)⟩,⟨Z1834,(R Z5493 u106 106),Z1834,Z1834⟩,⟨Z2659,(R Z5785 u56 56),Z2659,Z2659⟩,⟨Z3574,Z6570,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3642,(R (R Z6626 u64 64) u128 128),(R u65 Z20 65)⟩,⟨(R Z1142 u88 88),Z4610,(R (R Z7790 u64 64) u128 128),(R Z1142 u88 88)⟩,⟨(R u45 Z1873 45),(R Z5517 u56 56),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2731,Z5810,Z2731,Z2731⟩⟩,⟨⟨(R u65 Z221 65),Z3883,Z6840,(R u65 Z221 65)⟩,⟨Z1347,Z4699,Z1347,Z1347⟩,⟨(R u109 Z2122 109),Z5589,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u49 Z2908 49),Z5915,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R (R Z510 u78 78) u106 106),(R Z4354 u56 56),Z7175,(R (R Z510 u78 78) u106 106)⟩,⟨(R u93 Z1496 93),(R Z5264 u56 56),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2326 109),Z5671,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u44 Z3066 44),Z6162,(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨(R u84 Z920 84),Z4502,(R Z7578 u28 28),(R u84 Z920 84)⟩,⟨Z1733,Z5441,Z1733,Z1733⟩,⟨(R u49 Z2528 49),(R Z5739 u56 56),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3385,Z6410,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3715,Z6692,(R u1 Z37 1)⟩,⟨Z1169,(R Z4632 u103 103),Z1169,Z1169⟩,⟨Z1949,(R Z5538 u56 56),Z1949,Z1949⟩,⟨Z2773,(R Z5826 u103 103),Z2773,Z2773⟩⟩,⟨⟨(R u72 Z289 72),Z4210,(R (R Z6877 u64 64) u128 128),(R u72 Z289 72)⟩,⟨(R Z1381 u28 28),Z4726,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2215,Z5611,Z2215,Z2215⟩,⟨Z2976,(R (R Z6026 u64 64) u128 128),Z2976,Z2976⟩⟩,⟨⟨Z558,(R Z4390 u103 103),Z7249,Z558⟩,⟨(R u93 Z1528 93),(R Z5281 u56 56),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R Z2381 u78 78) u106 106),(R Z5690 u106 106),(R (R Z2381 u78 78) u106 106),(R (R Z2381 u78 78) u106 106)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6200,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u84 Z967 84),Z4532,(R (R Z7641 u28 28) u88 88),(R u84 Z967 84)⟩,⟨Z1786,Z5462,Z1786,Z1786⟩,⟨(R u49 Z2576 49),Z5756,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3489,(R Z6476 u88 88),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3773,(R (R Z6747 u64 64) u128 128),(R u65 Z69 65)⟩,⟨(R (R Z1222 u8 8) u20 20),(R Z4654 u106 106),(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨Z1976,Z5556,Z1976,Z1976⟩,⟨Z2802,(R Z5842 u106 106),Z2802,Z2802⟩⟩,⟨⟨Z343,Z4235,(R (R (R Z6991 u28 28) u64 64) u128 128),Z343⟩,⟨Z1409,Z5226,Z1409,Z1409⟩,⟨(R u44 Z2247 44),(R Z5631 u103 103),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3009,Z6068,Z3009,Z3009⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z4422,(R (R Z7319 u64 64) u128 128),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u29 Z1569 29),(R Z5297 u106 106),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2421 109),Z5707,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R Z3232 u64 64),Z6254,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u84 Z1031 84),(R Z4559 u103 103),(R Z7691 u28 28),(R u84 Z1031 84)⟩,⟨Z1822,Z5480,Z1822,Z1822⟩,⟨(R u113 Z2614 113),(R Z5773 u106 106),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3545,Z6538,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3854,Z6809,(R u65 Z118 65)⟩,⟨Z1315,(R Z4672 u106 106),Z1315,Z1315⟩,⟨(R (R Z2053 u8 8) u56 56),Z5572,(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨(R Z2839 u103 103),(R Z5858 u56 56),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u65 Z441 65),Z4316,(R (R Z7107 u28 28) u88 88),(R u65 Z441 65)⟩,⟨(R u29 Z1469 29),Z5244,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2300 45),(R Z5648 u56 56),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3037,Z6114,Z3037,Z3037⟩⟩,⟨⟨(R u80 Z813 80),Z4458,(R (R Z7391 u64 64) u128 128),(R u80 Z813 80)⟩,⟨(R (R Z1630 u16 16) u64 64),Z5419,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2510 113),Z5723,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3325,(R Z6356 u88 88),Z3325,Z3325⟩⟩,⟨⟨Z1091,Z4586,Z7742,Z1091⟩,⟨(R u44 Z1838 44),Z5497,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2666,(R Z5790 u103 103),Z2666,Z2666⟩,⟨Z3591,Z6584,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3675,Z6658,(R u65 Z24 65)⟩,⟨Z1146,Z4615,(R (R Z7814 u64 64) u128 128),Z1146⟩,⟨(R u109 Z1906 109),Z5523,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2751,Z5814,Z2751,Z2751⟩⟩,⟨⟨Z244,Z3907,Z6846,Z244⟩,⟨Z1351,Z4704,Z1351,Z1351⟩,⟨(R u44 Z2150 44),Z5595,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u113 Z2934 113),Z5974,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u12 Z517 12),Z4366,Z7180,(R u12 Z517 12)⟩,⟨Z1500,Z5268,Z1500,Z1500⟩,⟨(R u45 Z2331 45),Z5678,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3093,Z6170,Z3093,Z3093⟩⟩,⟨⟨(R u84 Z924 84),Z4512,Z7589,(R u84 Z924 84)⟩,⟨Z1737,(R Z5447 u106 106),Z1737,Z1737⟩,⟨(R u49 Z2532 49),(R Z5743 u56 56),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3452,Z6430,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3737,(R (R Z6700 u64 64) u128 128),(R u1 Z41 1)⟩,⟨Z1186,(R Z4638 u103 103),Z1186,Z1186⟩,⟨Z1960,Z5542,Z1960,Z1960⟩,⟨Z2777,(R Z5830 u103 103),Z2777,Z2777⟩⟩,⟨⟨Z314,Z4215,Z6903,Z314⟩,⟨(R Z1385 u28 28),Z5208,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2233,Z5616,Z2233,Z2233⟩,⟨Z2987,Z6034,Z2987,Z2987⟩⟩,⟨⟨(R Z562 u76 76),(R Z4395 u106 106),(R (R Z7256 u64 64) u128 128),(R Z562 u76 76)⟩,⟨(R u93 Z1535 93),(R (R Z5285 u103 103) u106 106),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2385 45),(R Z5694 u56 56),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R Z3179 u64 64),Z6214,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u84 Z971 84),(R Z4538 u56 56),(R Z7646 u88 88),(R u84 Z971 84)⟩,⟨Z1799,Z5467,Z1799,Z1799⟩,⟨(R u49 Z2586 49),(R (R Z5761 u103 103) u106 106),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3498,(R Z6494 u28 28),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z88,Z3799,Z6755,Z88⟩,⟨Z1254,(R (R Z4659 u56 56) u106 106),Z1254,Z1254⟩,⟨Z1993,(R Z5560 u103 103),Z1993,Z1993⟩,⟨Z2815,(R Z5846 u106 106),Z2815,Z2815⟩⟩,⟨⟨(R u72 Z383 72),(R Z4240 u56 56),Z7010,(R u72 Z383 72)⟩,⟨Z1440,Z5230,Z1440,Z1440⟩,⟨(R u44 (R u12 Z2252 12) 44),(R Z5635 u106 106),(R u44 (R u12 Z2252 12) 44),(R u44 (R u12 Z2252 12) 44)⟩,⟨Z3017,Z6082,Z3017,Z3017⟩⟩,⟨⟨Z724,Z4432,(R (R Z7331 u64 64) u128 128),Z724⟩,⟨(R u93 Z1583 93),Z5301,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z5711,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3237,Z6262,Z3237,Z3237⟩⟩,⟨⟨(R (R u84 Z1038 84) u88 88),(R Z4563 u106 106),(R (R (R Z7704 u28 28) u64 64) u128 128),(R (R u84 Z1038 84) u88 88)⟩,⟨(R u44 Z1826 44),(R (R Z5484 u56 56) u103 103),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2626,Z5777,Z2626,Z2626⟩,⟨Z3559,Z6554,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3866,(R Z6819 u88 88),(R u65 Z128 65)⟩,⟨(R Z1329 u28 28),(R Z4679 u56 56),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨Z2068,(R Z5577 u56 56),Z2068,Z2068⟩,⟨Z2878,Z5862,Z2878,Z2878⟩⟩,⟨⟨Z459,Z4330,(R (R (R Z7127 u28 28) u64 64) u128 128),Z459⟩,⟨(R u93 Z1484 93),(R Z5250 u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2314 109),(R Z5656 u106 106),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3043,Z6130,Z3043,Z3043⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4470,(R Z7489 u88 88),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u80 Z1644 80),Z5425,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2514 113),(R Z5727 u103 103),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3335,Z6366,Z3335,Z3335⟩⟩,⟨⟨Z1105,(R Z4592 u103 103),(R (R Z7747 u64 64) u128 128),Z1105⟩,⟨Z1850,Z5501,Z1850,Z1850⟩,⟨(R u84 Z2670 84),(R Z5794 u103 103),(R u84 Z2670 84),(R u84 Z2670 84)⟩,⟨Z3613,Z6594,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3682,(R (R Z6672 u64 64) u128 128),(R u65 Z28 65)⟩,⟨Z1151,(R (R Z4622 u103 103) u106 106),Z1151,Z1151⟩,⟨Z1931,(R Z5528 u56 56),Z1931,Z1931⟩,⟨Z2762,(R (R Z5818 u103 103) u106 106),Z2762,Z2762⟩⟩,⟨⟨(R u14 Z264 14),Z4196,Z6851,(R u14 Z264 14)⟩,⟨Z1356,(R Z4710 u56 56),Z1356,Z1356⟩,⟨Z2161,Z5602,Z2161,Z2161⟩,⟨Z2958,Z5990,Z2958,Z2958⟩⟩,⟨⟨Z524,Z4377,Z7210,Z524⟩,⟨(R u29 Z1504 29),Z5272,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2335 45),(R Z5682 u103 103),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3102 u108 108),Z6182,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z928,Z4520,(R (R Z7611 u64 64) u128 128),Z928⟩,⟨Z1757,Z5451,Z1757,Z1757⟩,⟨(R u113 Z2552 113),(R Z5747 u56 56),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3458,(R (R Z6446 u64 64) u128 128),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3756,(R (R Z6708 u64 64) u128 128),(R u1 Z45 1)⟩,⟨Z1192,(R Z4643 u103 103),Z1192,Z1192⟩,⟨Z1967,(R Z5547 u56 56),Z1967,Z1967⟩,⟨Z2781,(R (R Z5834 u56 56) u103 103),Z2781,Z2781⟩⟩,⟨⟨(R Z321 u8 8),(R Z4222 u103 103),(R Z6921 u28 28),(R Z321 u8 8)⟩,⟨Z1400,(R Z5215 u106 106),Z1400,Z1400⟩,⟨(R Z2237 u108 108),Z5623,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R Z2995 u106 106),Z6046,(R Z2995 u106 106),(R Z2995 u106 106)⟩⟩,⟨⟨(R u44 (R u12 Z569 12) 44),Z4404,Z7266,(R u44 (R u12 Z569 12) 44)⟩,⟨(R u29 Z1555 29),(R Z5289 u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2395 45),(R Z5698 u56 56),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3183,Z6222,Z3183,Z3183⟩⟩,⟨⟨(R u84 Z1017 84),Z4547,(R Z7661 u88 88),(R u84 Z1017 84)⟩,⟨(R Z1813 u103 103),Z5471,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2590 49),(R Z5765 u103 103),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3506,(R Z6514 u28 28),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3816,(R (R Z6763 u64 64) u128 128),(R u1 Z92 1)⟩,⟨(R u93 Z1281 93),(R Z4663 u106 106),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2001,(R Z5564 u103 103),Z2001,Z2001⟩,⟨Z2822,(R Z5850 u106 106),Z2822,Z2822⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z4246,(R (R Z7052 u64 64) u128 128),(R u80 (R u72 Z390 72) 80)⟩,⟨Z1446,Z5234,Z1446,Z1446⟩,⟨(R u44 (R u12 Z2257 12) 44),(R Z5639 u56 56),(R u44 (R u12 Z2257 12) 44),(R u44 (R u12 Z2257 12) 44)⟩,⟨Z3028,Z6090,Z3028,Z3028⟩⟩,⟨⟨(R Z750 u13 13),(R Z4443 u106 106),(R Z7345 u28 28),(R Z750 u13 13)⟩,⟨(R u93 Z1593 93),Z5305,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2490 49),Z5715,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z3260 u128 128),Z6282,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u29 Z1044 29),(R Z4575 u56 56),(R (R (R Z7726 u28 28) u64 64) u128 128),(R u29 Z1044 29)⟩,⟨Z1830,(R Z5488 u106 106),Z1830,Z1830⟩,⟨(R (R Z2651 u20 20) u56 56),Z5781,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩,⟨Z3566,Z6562,Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z141,Z3875,(R (R (R Z6828 u64 64) u88 88) u128 128),Z141⟩,⟨Z1336,Z4686,Z1336,Z1336⟩,⟨(R u72 Z2072 72),(R Z5581 u56 56),(R u72 Z2072 72),(R u72 Z2072 72)⟩,⟨(R (R Z2890 u88 88) u128 128),Z5866,(R (R Z2890 u88 88) u128 128),(R (R Z2890 u88 88) u128 128)⟩⟩,⟨⟨(R u14 (R u12 Z471 12) 14),(R Z4338 u103 103),(R (R Z7136 u64 64) u128 128),(R u14 (R u12 Z471 12) 14)⟩,⟨(R u93 Z1488 93),(R Z5254 u56 56),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2318 109),Z5660,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3048,Z6138,Z3048,Z3048⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4478,(R Z7517 u28 28),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5430,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2518 113),(R Z5731 u103 103),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3352,Z6384,Z3352,Z3352⟩⟩,⟨⟨Z1114,Z4599,(R (R Z7765 u64 64) u128 128),Z1114⟩,⟨Z1857,(R Z5505 u56 56),Z1857,Z1857⟩,⟨(R u84 Z2674 84),(R (R Z5798 u56 56) u106 106),(R u84 Z2674 84),(R u84 Z2674 84)⟩,⟨Z3618,Z6606,Z3618,Z3618⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3635,Z6618,(R u1 Z11 1)⟩,⟨Z1138,(R Z4606 u56 56),(R (R Z7775 u64 64) u128 128),Z1138⟩,⟨(R Z1868 u108 108),(R Z5514 u106 106),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u113 Z2714 113),(R Z5807 u56 56),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u84 Z183 84),Z3880,(R Z6835 u28 28),(R u84 Z183 84)⟩,⟨Z1344,(R Z4695 u56 56),Z1344,Z1344⟩,⟨(R u45 Z2084 45),Z5586,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u49 Z2901 49),(R Z5871 u56 56),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),Z4350,(R (R Z7151 u64 64) u128 128),(R (R (R Z507 u76 76) u78 78) u106 106)⟩,⟨(R u93 Z1493 93),(R Z5261 u106 106),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2323 109),Z5666,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3054,Z6154,Z3054,Z3054⟩⟩,⟨⟨(R Z904 u20 20),Z4495,(R (R Z7567 u28 28) u88 88),(R Z904 u20 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5438,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2525 49),(R Z5736 u106 106),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3375,(R (R Z6400 u64 64) u128 128),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3697,(R (R Z6686 u64 64) u128 128),(R u65 Z34 65)⟩,⟨Z1161,(R Z4627 u103 103),Z1161,Z1161⟩,⟨Z1945,(R Z5535 u106 106),Z1945,Z1945⟩,⟨Z2770,(R Z5823 u103 103),Z2770,Z2770⟩⟩,⟨⟨(R u72 Z277 72),Z4206,(R (R Z6862 u64 64) u128 128),(R u72 Z277 72)⟩,⟨Z1374,(R Z4720 u56 56),Z1374,Z1374⟩,⟨Z2203,Z5607,Z2203,Z2203⟩,⟨Z2967,Z6010,Z2967,Z2967⟩⟩,⟨⟨Z555,Z4384,(R (R (R Z7237 u64 64) u88 88) u128 128),Z555⟩,⟨(R u29 Z1509 29),(R Z5277 u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2357 109),(R Z5687 u106 106),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z6194,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R Z957 u20 20),(R Z4527 u106 106),(R (R Z7638 u28 28) u88 88),(R Z957 u20 20)⟩,⟨(R Z1763 u106 106),Z5459,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2557 113),Z5752,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3465,(R Z6464 u88 88),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3764,(R (R Z6730 u64 64) u128 128),(R u65 Z66 65)⟩,⟨(R Z1198 u88 88),(R Z4650 u106 106),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1973,(R Z5552 u106 106),Z1973,Z1973⟩,⟨Z2786,(R (R Z5839 u56 56) u106 106),Z2786,Z2786⟩⟩,⟨⟨(R u72 Z332 72),Z4230,(R (R Z6971 u28 28) u88 88),(R u72 Z332 72)⟩,⟨Z1406,Z5221,Z1406,Z1406⟩,⟨(R u44 Z2243 44),(R (R Z5628 u56 56) u103 103),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3004,(R Z6058 u28 28),Z3004,Z3004⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4416,(R (R Z7291 u64 64) u128 128),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1566 29),(R (R Z5294 u56 56) u106 106),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2411 109),(R Z5703 u56 56),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R Z3208 u128 128),Z6242,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u84 Z1025 84),Z4555,(R (R (R Z7686 u64 64) u88 88) u128 128),(R u84 Z1025 84)⟩,⟨Z1819,(R Z5477 u56 56),Z1819,Z1819⟩,⟨(R u113 Z2605 113),(R (R Z5770 u56 56) u106 106),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3536,(R (R (R Z6532 u28 28) u64 64) u128 128),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3845,Z6775,(R u1 Z103 1)⟩,⟨(R u93 Z1299 93),(R Z4669 u106 106),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2035,(R Z5569 u106 106),Z2035,Z2035⟩,⟨(R Z2836 u103 103),Z5855,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u1 Z408 1),Z4252,Z7082,(R u1 Z408 1)⟩,⟨(R u84 Z1457 84),Z5241,(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨(R u44 (R u12 Z2262 12) 44),Z5645,(R u44 (R u12 Z2262 12) 44),(R u44 (R u12 Z2262 12) 44)⟩,⟨Z3033,(R (R Z6100 u64 64) u128 128),Z3033,Z3033⟩⟩,⟨⟨Z776,Z4451,Z7371,Z776⟩,⟨(R (R Z1627 u16 16) u28 28),Z5310,(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨(R u113 Z2507 113),Z5720,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3319,(R (R Z6292 u64 64) u128 128),Z3319,Z3319⟩⟩,⟨⟨(R u93 Z1082 93),Z4582,Z7736,(R u93 Z1082 93)⟩,⟨(R u44 Z1835 44),Z5494,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u84 Z2661 84),Z5787,(R u84 Z2661 84),(R u84 Z2661 84)⟩,⟨Z3575,Z6572,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3645,(R (R Z6628 u64 64) u128 128),(R u65 Z21 65)⟩,⟨(R Z1143 u88 88),Z4611,Z7806,(R Z1143 u88 88)⟩,⟨(R u45 Z1885 45),Z5520,(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨Z2734,(R Z5811 u56 56),Z2734,Z2734⟩⟩,⟨⟨(R u65 Z226 65),Z3884,Z6843,(R u65 Z226 65)⟩,⟨Z1348,Z4700,Z1348,Z1348⟩,⟨(R Z2133 u106 106),Z5592,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u113 Z2921 113),Z5935,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u106 106),(R Z4356 u56 56),(R Z7177 u28 28),(R (R (R Z511 u76 76) u78 78) u106 106)⟩,⟨(R u93 Z1497 93),Z5265,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2328 109),(R Z5672 u103 103),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3080,Z6164,Z3080,Z3080⟩⟩,⟨⟨(R u84 Z921 84),Z4506,(R Z7580 u28 28),(R u84 Z921 84)⟩,⟨Z1734,Z5442,Z1734,Z1734⟩,⟨(R u49 Z2529 49),Z5740,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3433,Z6414,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3719,Z6694,(R u1 Z38 1)⟩,⟨Z1170,(R (R Z4635 u56 56) u103 103),Z1170,Z1170⟩,⟨Z1950,Z5539,Z1950,Z1950⟩,⟨Z2774,(R Z5827 u103 103),Z2774,Z2774⟩⟩,⟨⟨Z292,Z4211,(R (R Z6880 u64 64) u128 128),Z292⟩,⟨(R Z1382 u28 28),Z4730,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2229,Z5612,Z2229,Z2229⟩,⟨Z2979,(R (R Z6028 u64 64) u128 128),Z2979,Z2979⟩⟩,⟨⟨(R Z559 u76 76),(R Z4392 u103 103),Z7251,(R Z559 u76 76)⟩,⟨(R u93 Z1530 93),Z5282,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2382,(R Z5691 u106 106),Z2382,Z2382⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6202,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u84 Z968 84),Z4534,(R (R (R (R Z7642 u28 28) u64 64) u88 88) u128 128),(R u84 Z968 84)⟩,⟨Z1787,Z5464,Z1787,Z1787⟩,⟨(R u49 Z2577 49),Z5758,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3491,(R Z6478 u88 88),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3793,Z6748,(R u65 Z70 65)⟩,⟨(R (R (R Z1224 u8 8) u20 20) u56 56),(R Z4655 u106 106),(R (R (R Z1224 u8 8) u20 20) u56 56),(R (R (R Z1224 u8 8) u20 20) u56 56)⟩,⟨Z1983,Z5557,Z1983,Z1983⟩,⟨Z2804,(R (R Z5843 u56 56) u106 106),Z2804,Z2804⟩⟩,⟨⟨(R Z352 u103 103),Z4236,Z6993,(R Z352 u103 103)⟩,⟨Z1410,(R Z5227 u103 103),Z1410,Z1410⟩,⟨(R u44 Z2248 44),(R Z5632 u106 106),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3011,Z6070,Z3011,Z3011⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4426,(R Z7320 u88 88),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u93 Z1580 93),Z5298,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2424 109),Z5708,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R Z3233 u64 64),Z6256,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u84 Z1035 84),(R Z4560 u103 103),(R (R (R Z7696 u28 28) u64 64) u128 128),(R u84 Z1035 84)⟩,⟨(R u44 Z1823 44),(R (R Z5481 u103 103) u106 106),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u113 Z2615 113),Z5774,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3546,Z6540,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3855,Z6810,(R u65 Z125 65)⟩,⟨Z1316,Z4675,Z1316,Z1316⟩,⟨(R (R Z2055 u8 8) u56 56),(R Z5573 u56 56),(R (R Z2055 u8 8) u56 56),(R (R Z2055 u8 8) u56 56)⟩,⟨Z2867,(R Z5859 u56 56),Z2867,Z2867⟩⟩,⟨⟨(R u65 Z446 65),Z4318,(R Z7110 u88 88),(R u65 Z446 65)⟩,⟨(R u29 Z1473 29),Z5245,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2304 45),(R Z5649 u56 56),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3038,Z6118,Z3038,Z3038⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z4462,(R (R Z7394 u64 64) u128 128),(R u80 (R u72 Z823 72) 80)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z5421,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2511 113),Z5724,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3326,(R Z6358 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z1095,Z4587,Z7743,Z1095⟩,⟨Z1845,Z5498,Z1845,Z1845⟩,⟨(R u84 Z2667 84),(R Z5791 u103 103),(R u84 Z2667 84),(R u84 Z2667 84)⟩,⟨Z3593,Z6586,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3677,Z6662,(R u65 Z25 65)⟩,⟨(R Z1147 u88 88),Z4616,(R (R Z7848 u64 64) u128 128),(R Z1147 u88 88)⟩,⟨(R u109 Z1917 109),(R Z5525 u106 106),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2752,Z5815,Z2752,Z2752⟩⟩,⟨⟨Z247,Z3927,(R (R Z6847 u64 64) u128 128),Z247⟩,⟨Z1353,Z4706,Z1353,Z1353⟩,⟨(R u44 Z2151 44),Z5597,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z2942,Z5978,Z2942,Z2942⟩⟩,⟨⟨(R u12 Z518 12),Z4368,Z7182,(R u12 Z518 12)⟩,⟨(R u29 Z1501 29),(R Z5269 u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2332 45),Z5679,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R (R Z3099 u108 108) u128 128),Z6171,(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩,⟨⟨(R u84 Z925 84),Z4514,Z7591,(R u84 Z925 84)⟩,⟨Z1750,Z5448,Z1750,Z1750⟩,⟨(R u113 Z2549 113),Z5744,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3454,Z6434,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3738,Z6702,(R u1 Z42 1)⟩,⟨Z1187,(R Z4639 u103 103),Z1187,Z1187⟩,⟨Z1962,(R Z5544 u106 106),Z1962,Z1962⟩,⟨Z2778,(R Z5831 u103 103),Z2778,Z2778⟩⟩,⟨⟨Z315,Z4216,(R Z6905 u88 88),Z315⟩,⟨Z1394,Z5209,Z1394,Z1394⟩,⟨Z2234,(R Z5617 u103 103),Z2234,Z2234⟩,⟨Z2990,Z6035,Z2990,Z2990⟩⟩,⟨⟨(R Z563 u76 76),Z4398,Z7257,(R Z563 u76 76)⟩,⟨(R Z1552 u78 78),(R Z5286 u103 103),(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u45 Z2386 45),Z5695,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R Z3180 u64 64),Z6215,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z979,Z4541,(R (R (R Z7651 u64 64) u88 88) u128 128),Z979⟩,⟨Z1800,Z5468,Z1800,Z1800⟩,⟨(R u49 Z2587 49),(R Z5762 u103 103),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3500,(R Z6498 u28 28),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3800,Z6756,(R u1 Z89 1)⟩,⟨(R u29 Z1255 29),(R (R Z4660 u56 56) u106 106),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1996,(R Z5561 u103 103),Z1996,Z1996⟩,⟨Z2817,(R (R Z5847 u56 56) u106 106),Z2817,Z2817⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4242,(R (R Z7015 u64 64) u128 128),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u84 Z1441 84),(R Z5231 u56 56),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u44 Z2253 44),(R Z5636 u106 106),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3018,Z6084,Z3018,Z3018⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z4434,(R (R Z7332 u28 28) u88 88),(R (R Z745 u13 13) u16 16)⟩,⟨(R u93 Z1590 93),Z5302,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u80 Z2470 80),Z5712,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3254,Z6270,Z3254,Z3254⟩⟩,⟨⟨(R (R u84 Z1040 84) u88 88),(R Z4564 u106 106),(R Z7706 u28 28),(R (R u84 Z1040 84) u88 88)⟩,⟨(R u44 Z1827 44),(R Z5485 u103 103),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2628,Z5778,Z2628,Z2628⟩,⟨Z3560,Z6556,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3868,(R Z6820 u88 88),(R u65 Z129 65)⟩,⟨(R Z1330 u28 28),Z4682,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u72 Z2069 72),Z5578,(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R Z2887 u128 128),(R Z5863 u56 56),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u14 (R u12 Z460 12) 14),Z4332,Z7128,(R u14 (R u12 Z460 12) 14)⟩,⟨(R u93 Z1485 93),(R Z5251 u106 106),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2315 109),Z5657,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3044,Z6132,Z3044,Z3044⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4472,(R Z7490 u28 28),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1654 u88 88) u128 128),Z5426,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u113 Z2515 113),(R (R Z5728 u56 56) u103 103),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3337,Z6368,Z3337,Z3337⟩⟩,⟨⟨Z1107,(R Z4594 u106 106),Z7754,Z1107⟩,⟨Z1851,Z5502,Z1851,Z1851⟩,⟨Z2671,(R Z5795 u103 103),Z2671,Z2671⟩,⟨Z3614,Z6596,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3684,Z6674,(R u65 Z29 65)⟩,⟨Z1154,(R (R Z4623 u103 103) u106 106),Z1154,Z1154⟩,⟨Z1936,Z5529,Z1936,Z1936⟩,⟨Z2763,(R (R (R Z5819 u56 56) u103 103) u106 106),Z2763,Z2763⟩⟩,⟨⟨(R u14 Z265 14),Z4198,Z6852,(R u14 Z265 14)⟩,⟨Z1357,(R Z4711 u56 56),Z1357,Z1357⟩,⟨Z2189,Z5603,Z2189,Z2189⟩,⟨Z2959,Z5992,Z2959,Z2959⟩⟩,⟨⟨Z531,Z4380,(R (R Z7214 u64 64) u128 128),Z531⟩,⟨(R u29 Z1505 29),(R Z5273 u56 56),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 (R u14 Z2336 14) 45),(R (R Z5683 u56 56) u103 103),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨(R (R Z3103 u108 108) u128 128),(R Z6186 u88 88),(R (R Z3103 u108 108) u128 128),(R (R Z3103 u108 108) u128 128)⟩⟩,⟨⟨Z934,(R Z4522 u103 103),(R (R Z7626 u64 64) u128 128),Z934⟩,⟨(R Z1759 u106 106),Z5453,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2553 113),(R Z5748 u56 56),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3460,(R (R Z6448 u64 64) u128 128),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3758,(R (R Z6710 u64 64) u128 128),(R u65 Z62 65)⟩,⟨Z1193,(R Z4644 u103 103),Z1193,Z1193⟩,⟨Z1968,Z5548,Z1968,Z1968⟩,⟨Z2782,(R Z5835 u103 103),Z2782,Z2782⟩⟩,⟨⟨(R Z323 u8 8),(R Z4225 u106 106),(R (R Z6931 u64 64) u128 128),(R Z323 u8 8)⟩,⟨Z1401,Z5216,Z1401,Z1401⟩,⟨(R Z2238 u108 108),Z5624,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z2996 u106 106),Z6048,(R Z2996 u106 106),(R Z2996 u106 106)⟩⟩,⟨⟨(R u44 (R u12 Z574 12) 44),(R Z4406 u56 56),(R (R Z7271 u64 64) u128 128),(R u44 (R u12 Z574 12) 44)⟩,⟨(R u29 Z1556 29),(R Z5290 u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2396 45),Z5699,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3202,Z6226,Z3202,Z3202⟩⟩,⟨⟨(R u84 Z1018 84),Z4550,(R Z7663 u88 88),(R u84 Z1018 84)⟩,⟨(R Z1814 u103 103),Z5472,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2591 49),(R Z5766 u103 103),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3524,(R Z6518 u28 28),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3817,Z6766,(R u1 Z99 1)⟩,⟨(R u93 Z1286 93),(R Z4664 u106 106),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2003,(R Z5565 u103 103),Z2003,Z2003⟩,⟨Z2828,(R Z5851 u106 106),Z2828,Z2828⟩⟩,⟨⟨(R u72 Z392 72),Z4247,Z7055,(R u72 Z392 72)⟩,⟨(R u84 Z1448 84),Z5235,(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨(R u44 (R u12 Z2258 12) 44),Z5640,(R u44 (R u12 Z2258 12) 44),(R u44 (R u12 Z2258 12) 44)⟩,⟨Z3029,Z6092,Z3029,Z3029⟩⟩,⟨⟨(R u80 Z755 80),(R Z4444 u106 106),(R Z7351 u28 28),(R u80 Z755 80)⟩,⟨(R u93 Z1594 93),Z5306,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2494 49),Z5716,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨(R Z3261 u128 128),Z6286,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z1065,(R Z4576 u56 56),(R (R (R Z7731 u28 28) u64 64) u128 128),Z1065⟩,⟨Z1831,(R Z5489 u106 106),Z1831,Z1831⟩,⟨(R Z2652 u20 20),Z5782,(R Z2652 u20 20),(R Z2652 u20 20)⟩,⟨Z3569,Z6564,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z3876,(R Z6829 u28 28),(R (R Z164 u8 8) u20 20)⟩,⟨Z1337,Z4687,Z1337,Z1337⟩,⟨Z2073,(R Z5582 u56 56),Z2073,Z2073⟩,⟨(R (R Z2891 u88 88) u128 128),Z5867,(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩,⟨⟨(R u14 (R u12 Z472 12) 14),(R Z4340 u103 103),Z7137,(R u14 (R u12 Z472 12) 14)⟩,⟨(R u93 Z1489 93),Z5256,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2319 109),Z5661,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3049,Z6140,Z3049,Z3049⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4486 u106 106),(R (R (R Z7521 u28 28) u64 64) u128 128),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5431,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2519 113),(R Z5732 u106 106),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3353,Z6386,Z3353,Z3353⟩⟩,⟨⟨Z1116,Z4600,(R (R Z7767 u64 64) u128 128),Z1116⟩,⟨Z1860,Z5506,Z1860,Z1860⟩,⟨Z2675,(R Z5799 u106 106),Z2675,Z2675⟩,⟨Z3619,Z6610,Z3619,Z3619⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36391 ok36391)
