import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H4_R1_H3_R1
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
private def s37959 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375413) (lf 1152999579327774732) (lf 57349)) (node (lf 15772016811) (lf 918834390481076278) (lf 15772016811) (lf 15772016811)) (node (lf 44535120453641) (lf 864786790262095912) (lf 44535120453641) (lf 44535120453641)) (node (lf 7852564517) (lf 1130534357884059662) (lf 7852564517) (lf 7852564517))) (node (node (lf 4899086345) (lf 3342697) (lf 7969930266636251168782) (lf 4899086345)) (node (lf 12282388627) (lf 900805692213133328) (lf 12282388627) (lf 12282388627)) (node (lf 16040730767) (lf 7527172396562072010796) (lf 16040730767) (lf 16040730767)) (node (lf 130307497500845) (lf 1107975678689460260) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 12013707411) (lf 139648916504592) (lf 9002758795676143108132) (lf 12013707411)) (node (lf 35737953558569) (lf 918839882200645648) (lf 35737953558569) (lf 35737953558569)) (node (lf 135804250415255) (lf 7896071254737473241142) (lf 135804250415255) (lf 135804250415255)) (node (lf 65428660084791) (lf 127553751547974) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 86441664369572064459407374) (lf 109962102112296) (lf 9076861034940148318264) (lf 86441664369572064459407374)) (node (lf 12684992669) (lf 112155286634526) (lf 12684992669) (lf 12684992669)) (node (lf 8523620447) (lf 1130517864806744072) (lf 8523620447) (lf 8523620447)) (node (lf 17249050849) (lf 7969624018563054534664) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1597575) (lf 3547567) (lf 1153011673955860492) (lf 1597575)) (node (lf 1062952877763674276) (lf 1135012670153392192) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 119311039013061) (lf 918834384642424872) (lf 119311039013061) (lf 119311039013061)) (node (lf 7047274567) (lf 1130517865612050452) (lf 7047274567) (lf 7047274567))) (node (node (lf 11476787339) (lf 3539321) (lf 1153011674492731412) (lf 11476787339)) (node (lf 134702591025331) (lf 138546786844688) (lf 134702591025331) (lf 134702591025331)) (node (lf 14027432137) (lf 7084360467899201519662) (lf 14027432137) (lf 14027432137)) (node (lf 1958063) (lf 1130533259983028262) (lf 1958063) (lf 1958063))) (node (node (lf 810733704834072708) (lf 918820090991370268) (lf 1153029267752779812) (lf 810733704834072708)) (node (lf 105565532897460) (lf 1144031961552699408) (lf 105565532897460) (lf 105565532897460)) (node (lf 794713) (lf 9372080996614564446262) (lf 794713) (lf 794713)) (node (lf 7986913369) (lf 1130531063778312272) (lf 7986913369) (lf 7986913369))) (node (node (lf 88255274378863047984037892) (lf 819749701120606252) (lf 1153052359644790852) (lf 88255274378863047984037892)) (node (lf 17114341567) (lf 819750793317302302) (lf 17114341567) (lf 17114341567)) (node (lf 1585320401457348688) (lf 1130481581190922252) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3383707) (lf 7969669054559328321544) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4630683653) (lf 3391821) (lf 1153051256375050252) (lf 4630683653)) (node (lf 131403384971431) (lf 1144024264971190339) (lf 131403384971431) (lf 131403384971431)) (node (lf 1663051) (lf 1008918473160097832) (lf 1663051) (lf 1663051)) (node (lf 7047028777) (lf 137998776188950) (lf 7047028777) (lf 7047028777))) (node (node (lf 112710479093893) (lf 112163272884259) (lf 738672806958759958) (lf 112710479093893)) (node (lf 31339772796951) (lf 864785690750451728) (lf 31339772796951) (lf 31339772796951)) (node (lf 16309182611) (lf 8265042160611307880494) (lf 16309182611) (lf 16309182611)) (node (lf 1153052362330144976) (lf 1130533261190987832) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 1543675913) (lf 95668450738206) (lf 9076770951952484466724) (lf 1543675913)) (node (lf 1548467) (lf 7084324429206577840156) (lf 1548467) (lf 1548467)) (node (lf 1810635) (lf 9298122893429356281928) (lf 1810635) (lf 1810635)) (node (lf 2056435) (lf 1130538760896692312) (lf 2056435) (lf 2056435))) (node (node (lf 127005875364007) (lf 810743601377476654) (lf 9076861048134287851600) (lf 127005875364007)) (node (lf 565315) (lf 963870381587218462) (lf 565315) (lf 565315)) (node (lf 876645) (lf 972862741059141644) (lf 876645) (lf 876645)) (node (lf 3424537) (lf 7674674271766769500168) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1543626759) (lf 3539291) (lf 7969732108252646506510) (lf 1543626759)) (node (lf 3154452497) (lf 1144031961552699459) (lf 3154452497) (lf 3154452497)) (node (lf 130305886871749) (lf 9297942734051098345516) (lf 130305886871749) (lf 130305886871749)) (node (lf 68726792233005) (lf 882795697320525860) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 11745222791) (lf 100060054863888) (lf 1044917583901933590) (lf 11745222791)) (node (lf 135802102669479) (lf 819754091852234768) (lf 135802102669479) (lf 135802102669479)) (node (lf 1098997070428668052) (lf 7896071253637961613364) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 8389566517) (lf 1130531062973005892) (lf 8389566517) (lf 8389566517))) (node (node (lf 1269907) (lf 117660831105054) (lf 882806686732550200) (lf 1269907)) (node (lf 4362575917) (lf 7527172387765978988572) (lf 4362575917) (lf 4362575917)) (node (lf 6510321693) (lf 698136016694919176) (lf 6510321693) (lf 6510321693)) (node (lf 14093884496544902398014) (lf 1108015258624950299) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 57727112241161) (lf 864790095440904244) (lf 57727112241161) (lf 57727112241161)) (node (lf 15369576645) (lf 1135024762163740702) (lf 15369576645) (lf 15369576645)) (node (lf 1990891) (lf 738675560569667598) (lf 1990891) (lf 1990891)) (node (lf 3195173) (lf 7969930263337716285448) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 90119) (lf 3359031) (lf 6051207673089068548108) (lf 90119)) (node (lf 3020201997) (lf 1135007172595253302) (lf 3020201997) (lf 3020201997)) (node (lf 48933703852101) (lf 1008901980485435432) (lf 48933703852101) (lf 48933703852101)) (node (lf 15638241477) (lf 140754333843470) (lf 15638241477) (lf 15638241477))) (node (node (lf 9195012228) (lf 3309933) (lf 9076770939857856561166) (lf 9195012228)) (node (lf 1482805) (lf 1134992876326060048) (lf 1482805) (lf 1482805)) (node (lf 130855844003982) (lf 9371846803936382615596) (lf 130855844003982) (lf 130855844003982)) (node (lf 13503584176538450182190) (lf 1130504672680280102) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 14161436819) (lf 107212852936732) (lf 828752496087728164) (lf 14161436819)) (node (lf 3825655849) (lf 1144019866924613648) (lf 3825655849) (lf 3825655849)) (node (lf 9076798002144061571222) (lf 8265042165009354391606) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 135805995245751) (lf 130852286480454) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 15033958556) (lf 117660831105064) (lf 1044942872669372484) (lf 15033958556)) (node (lf 4362592311) (lf 139646432772126) (lf 4362592311) (lf 4362592311)) (node (lf 8523603999) (lf 1130531058946473992) (lf 8523603999) (lf 8523603999)) (node (lf 1157564759124213952) (lf 7969633025762309292040) (lf 1157564759124213952) (lf 1157564759124213952)))) (node (node (node (lf 1335443) (lf 3293509) (lf 9076626823570268815372) (lf 1335443)) (node (lf 1433647) (lf 1144021520621748288) (lf 1433647) (lf 1433647)) (node (lf 119310502109321) (lf 1144014369366392872) (lf 119310502109321) (lf 119310502109321)) (node (lf 7449927719) (lf 1062934734143586324) (lf 7449927719) (lf 7449927719))) (node (node (lf 15944059559947) (lf 3391869) (lf 1153022669609173012) (lf 15944059559947)) (node (lf 103916265447573) (lf 98959536488464) (lf 103916265447573) (lf 103916265447573)) (node (lf 1712329) (lf 9297969756748374245422) (lf 1712329) (lf 1712329)) (node (lf 16040911023) (lf 1130537658029604902) (lf 16040911023) (lf 16040911023))) (node (node (lf 3691241495) (lf 1008913529384468508) (lf 1062939679261245476) (lf 3691241495)) (node (lf 12886417588) (lf 85764591566876) (lf 12886417588) (lf 12886417588)) (node (lf 123709622509769) (lf 9298059838636526469184) (lf 123709622509769) (lf 123709622509769)) (node (lf 7986683961) (lf 1130534362313244752) (lf 7986683961) (lf 7986683961))) (node (node (lf 125906229502117) (lf 878307491996762156) (lf 140751447654470) (lf 125906229502117)) (node (lf 1581121) (lf 963865983540641822) (lf 1581121) (lf 1581121)) (node (lf 15101321425) (lf 738675560435449868) (lf 15101321425) (lf 15101321425)) (node (lf 3293449) (lf 6789140484234552836104) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11074084997) (lf 3244369) (lf 6124994650483552600078) (lf 11074084997)) (node (lf 131403384938639) (lf 1008918473160097859) (lf 131403384938639) (lf 131403384938639)) (node (lf 1663115) (lf 1135024762163740712) (lf 1663115) (lf 1663115)) (node (lf 128108541542600) (lf 1130531059885998102) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 918820095354028164) (lf 10938990608) (lf 1153011674626949142) (lf 918820095354028164)) (node (lf 65424633159703) (lf 1008900880973791248) (lf 65424633159703) (lf 65424633159703)) (node (lf 14161584277) (lf 9371864819434403758126) (lf 14161584277) (lf 14161584277)) (node (lf 140753462165712) (lf 1130537659237564472) (lf 140753462165712) (lf 140753462165712))) (node (node (lf 5972877321) (lf 98960543219742) (lf 1153049058962374692) (lf 5972877321)) (node (lf 1564851) (lf 8264916049926136627228) (lf 1564851) (lf 1564851)) (node (lf 1827019) (lf 9372081006510169096264) (lf 1827019) (lf 1827019)) (node (lf 14020088513050675347516) (lf 1130533264412213352) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1035923583015338118) (lf 864786790463569966) (lf 1153049062452035672) (lf 1035923583015338118)) (node (lf 1614019) (lf 900825483422728222) (lf 1614019) (lf 1614019)) (node (lf 876647) (lf 1062934733606715404) (lf 876647) (lf 876647)) (node (lf 3391773) (lf 8781478916191355863048) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4764917767) (lf 3440993) (lf 9076536752677232869390) (lf 4764917767)) (node (lf 4362444817) (lf 1135030264486920288) (lf 4362444817) (lf 4362444817)) (node (lf 130306155323533) (lf 7896017206044386557996) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906726061) (lf 936838892849070116) (lf 15906726061) (lf 15906726061))) (node (node (lf 44531361898509) (lf 109962102112272) (lf 1153035863883120662) (lf 44531361898509)) (node (lf 135801968418967) (lf 963869282075574288) (lf 135801968418967) (lf 135801968418967)) (node (lf 65426915254343) (lf 8265042163909842763828) (lf 65426915254343) (lf 65426915254343)) (node (lf 16980549861) (lf 1130534361507938372) (lf 16980549861) (lf 16980549861))) (node (node (lf 10478164980977407000588) (lf 138546787147806) (lf 936849882932101176) (lf 10478164980977407000588)) (node (lf 4094074909) (lf 9371846795140289593372) (lf 4094074909) (lf 4094074909)) (node (lf 1843421) (lf 1130485978969063432) (lf 1843421) (lf 1843421)) (node (lf 141304358953183) (lf 140754334613612) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 31338833158153) (lf 918841538447507508) (lf 31338833158153) (lf 31338833158153)) (node (lf 8412634141899923931268) (lf 1144052852273938462) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990819) (lf 828747553117241358) (lf 1990819) (lf 1990819)) (node (lf 3162407) (lf 1153035862943596552) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1106053) (lf 3391803) (lf 7231862344203410636812) (lf 1106053)) (node (lf 90673421238057828838834188) (lf 1144021519950659638) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 48933166948361) (lf 900818886352863272) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906676901) (lf 747682760227078164) (lf 15906676901) (lf 15906676901))) (node (node (lf 13422895238) (lf 3309935) (lf 7969669061156398088212) (lf 13422895238)) (node (lf 64325255864341) (lf 95660598870032) (lf 64325255864341) (lf 64325255864341)) (node (lf 1712209) (lf 9371864818334892130348) (lf 1712209) (lf 1712209)) (node (lf 17114718443) (lf 137999849930790) (lf 17114718443) (lf 17114718443))) (node (node (lf 3557007381) (lf 878296495806578716) (lf 1153022670682914852) (lf 3557007381)) (node (lf 4362543157) (lf 1135017065582231568) (lf 4362543157) (lf 4362543157)) (node (lf 1777753) (lf 8265060179407863906358) (lf 1777753) (lf 1777753)) (node (lf 135805189939383) (lf 135250333057094) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 303139) (lf 138549404860456) (lf 9076734940747651481668) (lf 303139)) (node (lf 4228309039) (lf 864785690750451742) (lf 4228309039) (lf 4228309039)) (node (lf 1827031) (lf 1130534357481406472) (lf 1827031) (lf 1827031)) (node (lf 3219847) (lf 6124985639985762959368) (lf 3219847) (lf 3219847)))) (node (node (node (lf 872488965) (lf 3227975) (lf 972854491232124940) (lf 872488965)) (node (lf 3154436111) (lf 963880282359513160) (lf 3154436111) (lf 3154436111)) (node (lf 128107132035209) (lf 1008911876090232872) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040927463) (lf 1130538756333289492) (lf 16040927463) (lf 16040927463))) (node (node (lf 42334217707533) (lf 3506557) (lf 7969930269934786052116) (lf 42334217707533)) (node (lf 134702322458773) (lf 112155286634512) (lf 134702322458773) (lf 134702322458773)) (node (lf 15101206733) (lf 8264961095818015064110) (lf 15101206733) (lf 15101206733)) (node (lf 16040960209) (lf 1130511270958104632) (lf 16040960209) (lf 16040960209))) (node (node (lf 47832447049751) (lf 1144000075715338268) (lf 8560226089090658467876) (lf 47832447049751)) (node (lf 1007677) (lf 819740897712603164) (lf 1007677) (lf 1007677)) (node (lf 761939) (lf 9371864829330008408128) (lf 761939) (lf 761939)) (node (lf 7047159865) (lf 140751448268880) (lf 7047159865) (lf 7047159865))) (node (node (lf 1026919682161262724) (lf 918841537910636588) (lf 1108013059601662022) (lf 1026919682161262724)) (node (lf 141300197744825) (lf 819754091852234782) (lf 141300197744825) (lf 141300197744825)) (node (lf 15101305041) (lf 828747552983023628) (lf 15101305041) (lf 15101305041)) (node (lf 3244301) (lf 1153011673687425032) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13221601413) (lf 3473751) (lf 7969669057857863204878) (lf 13221601413)) (node (lf 1071952929991475342) (lf 1135019269370642508) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 59928820162573) (lf 1144052852273938472) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906726059) (lf 1107970730551590934) (lf 15906726059) (lf 15906726059))) (node (node (lf 918828892453707908) (lf 94568939094032) (lf 828744799506333718) (lf 918828892453707908)) (node (lf 93696104703966975552176150) (lf 819750793317302288) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 16443449541) (lf 9298167915131978907694) (lf 16443449541) (lf 16443449541)) (node (lf 16577896691) (lf 140754334187576) (lf 16577896691) (lf 16577896691))) (node (node (lf 5973155861) (lf 105557613084702) (lf 1153055656032239652) (lf 5973155861)) (node (lf 1466539) (lf 7895990175650529263644) (lf 1466539) (lf 1466539)) (node (lf 2056403) (lf 9298167931624653324364) (lf 2056403) (lf 2056403)) (node (lf 141304224719085) (lf 1130537662458789992) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 31338833174565) (lf 1008901984982138926) (lf 9076897092324469669996) (lf 31338833174565)) (node (lf 11953940561512800755778) (lf 963880277192015902) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 1925349) (lf 1098963530625744908) (lf 1925349) (lf 1925349)) (node (lf 3522845) (lf 7674728314962298044424) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11208302727) (lf 3539297) (lf 7674674275065304383502) (lf 11208302727)) (node (lf 1369129474180055056) (lf 1144052852273938499) (lf 1369129474180055056) (lf 1369129474180055056)) (node (lf 8707854109071898132676) (lf 7527091331768779194412) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16980484325) (lf 1044925283906158628) (lf 16980484325) (lf 16980484325))) (node (node (lf 1140957193) (lf 117653516083216) (lf 9076861016248450646038) (lf 1140957193)) (node (lf 7010591510958326464662) (lf 864791188308672528) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 103367511432038939215151174) (lf 9298077846437966217268) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2023543) (lf 1130538759554515012) (lf 2023543) (lf 2023543))) (node (node (lf 14832345237) (lf 139651063988254) (lf 7969930289725995352120) (lf 14832345237)) (node (lf 8389107741) (lf 9371909845535072895004) (lf 8389107741) (lf 8389107741)) (node (lf 1810637) (lf 1130494775062216712) (lf 1810637) (lf 1810637)) (node (lf 9445881521099197104318) (lf 140754334629998) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 7046897705) (lf 1008905283517022260) (lf 7046897705) (lf 7046897705)) (node (lf 12027736550504384708614) (lf 864785690750451752) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7315726437) (lf 137998239318030) (lf 7315726437) (lf 7315726437)) (node (lf 3326247) (lf 1153049057083326472) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1597573) (lf 3440961) (lf 8560027917512914272268) (lf 1597573)) (node (lf 103915460010125) (lf 918841539252813888) (lf 103915460010125) (lf 103915460010125)) (node (lf 57729796874249) (lf 1135006070465789992) (lf 57729796874249) (lf 57729796874249)) (node (lf 9003074085041038983332) (lf 1130511268542185492) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 2885804043) (lf 3375481) (lf 738671707447132180) (lf 2885804043)) (node (lf 93091568025198314593337364) (lf 109955994861584) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 53331750363153) (lf 9298167914032467279916) (lf 53331750363153) (lf 53331750363153)) (node (lf 1958119) (lf 1130522264866586662) (lf 1958119) (lf 1958119))) (node (node (lf 12147925139) (lf 864780749122306076) (lf 8560172045895129923620) (lf 12147925139)) (node (lf 4362543145) (lf 1135019264605519888) (lf 4362543145) (lf 4362543145)) (node (lf 5973401673) (lf 9298122883533751631926) (lf 5973401673) (lf 5973401673)) (node (lf 1112522164304265398) (lf 972891874627551259) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1400995) (lf 783720904101576748) (lf 1153040265016705092) (lf 1400995)) (node (lf 8523341871) (lf 1008900880973791262) (lf 8523341871) (lf 8523341871)) (node (lf 53332555800657) (lf 1130538755527983112) (lf 53332555800657) (lf 53332555800657)) (node (lf 3416479) (lf 1153002877594271752) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1409392645) (lf 3408201) (lf 1153035863212032012) (lf 1409392645)) (node (lf 25841409253391) (lf 1008916280780783688) (lf 25841409253391) (lf 25841409253391)) (node (lf 1044949476249731208) (lf 1008916274136809512) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16040911015) (lf 747682760361295894) (lf 16040911015) (lf 16040911015))) (node (node (lf 81000834017446539126980612) (lf 3408255) (lf 1153055654958497812) (lf 81000834017446539126980612)) (node (lf 9002839869819446395028) (lf 139646432772112) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1990867) (lf 7896071250339426730030) (lf 1990867) (lf 1990867)) (node (lf 17248919785) (lf 1130522266074546232) (lf 17248919785) (lf 17248919785))) (node (node (lf 117657878806662) (lf 13086556190) (lf 9076734923155465437220) (lf 117657878806662)) (node (lf 417835) (lf 1134992876326158364) (lf 417835) (lf 417835)) (node (lf 778267) (lf 8265060189303468556360) (lf 778267) (lf 778267)) (node (lf 1024123) (lf 1062968269717995608) (lf 1024123) (lf 1024123))) (node (node (lf 88859811084653856798556166) (lf 1135001675037114412) (lf 8707836094666878156880) (lf 88859811084653856798556166)) (node (lf 17248559293) (lf 1008905279020367902) (lf 17248559293) (lf 17248559293)) (node (lf 17248821465) (lf 85221546967052) (lf 17248821465) (lf 17248821465)) (node (lf 3457297) (lf 8560036922513145774088) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1105927) (lf 3391835) (lf 6789140487533087719438) (lf 1105927)) (node (lf 3154485289) (lf 1008923970718318659) (lf 3154485289) (lf 3154485289)) (node (lf 100344827885064449117683724) (lf 7379481350381815316524) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1941613) (lf 747687708499165220) (lf 1941613) (lf 1941613))) (node (node (lf 9961448974183116652550) (lf 107214061027344) (lf 9076626829067826954262) (lf 9961448974183116652550)) (node (lf 135802102669491) (lf 963865983540641808) (lf 135802102669491) (lf 135802102669491)) (node (lf 16443285653) (lf 7379517383576880857140) (lf 16443285653) (lf 16443285653)) (node (lf 16309182643) (lf 1130517868833275972) (lf 16309182643) (lf 16309182643))) (node (node (lf 1261056277933621256) (lf 112161125400606) (lf 1153029267886997542) (lf 1261056277933621256)) (node (lf 2056363) (lf 7896017197248293535772) (lf 2056363) (lf 2056363)) (node (lf 9224371956932425629850) (lf 9372081014206750490710) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9335178535360133824700) (lf 1071986464089030764) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 2751782921) (lf 1135014320159031342) (lf 2751782921) (lf 2751782921)) (node (lf 11953940561512599404548) (lf 963882476215304222) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1925351) (lf 140747891376140) (lf 1925351) (lf 1925351)) (node (lf 3473695) (lf 936823494653034504) (lf 3473695) (lf 3473695)))) (node (node (node (lf 747680011046158471) (lf 3178857) (lf 936826793187917838) (lf 747680011046158471)) (node (lf 92487031301390908245950482) (lf 774704900767711248) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8707854109071898083468) (lf 7379562415175108132908) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16980484269) (lf 1071946881670430756) (lf 16980484269) (lf 16980484269))) (node (node (lf 10035389073414974177288) (lf 123158389325840) (lf 747687702794911780) (lf 10035389073414974177288)) (node (lf 1515577) (lf 1008906378532012048) (lf 1515577) (lf 1515577)) (node (lf 103367511432038939215052822) (lf 9371909858729212428340) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8523800631) (lf 138002668585030) (lf 8523800631) (lf 8523800631))) (node (node (lf 10551816850382935736334) (lf 98966985670696) (lf 8560262128882793775160) (lf 10551816850382935736334)) (node (lf 16980123837) (lf 98959536488478) (lf 16980123837) (lf 16980123837)) (node (lf 14832738461) (lf 1130511267736879112) (lf 14832738461) (lf 14832738461)) (node (lf 141304359002305) (lf 5239505895649074839560) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 11745468587) (lf 1144013269854871604) (lf 11745468587) (lf 11745468587)) (node (lf 57729259987013) (lf 1008900880973791272) (lf 57729259987013) (lf 57729259987013)) (node (lf 7852630117) (lf 1044920335231418382) (lf 7852630117) (lf 7852630117)) (node (lf 3211569) (lf 6051171644292049518604) (lf 3211569) (lf 3211569)))))) (node (node (node (node (node (lf 90117) (lf 3391797) (lf 6051198665889813790732) (lf 90117)) (node (lf 8633859947400709554314) (lf 963870381587218467) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57730333745223) (lf 900815587817930792) (lf 57730333745223) (lf 57730333745223)) (node (lf 6778560549) (lf 1098963530759962638) (lf 6778560549) (lf 6778560549))) (node (node (lf 40134926016521) (lf 3178861) (lf 8560226076996030562318) (lf 40134926016521)) (node (lf 16308953267) (lf 918820090991050768) (lf 16308953267) (lf 16308953267)) (node (lf 16040681615) (lf 7896107278036934131756) (lf 16040681615) (lf 16040681615)) (node (lf 139104127393965) (lf 1130538757407031332) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 14161191059) (lf 139646432993296) (lf 9076545771971115532324) (lf 14161191059)) (node (lf 4362543159) (lf 963875879145439248) (lf 4362543159) (lf 4362543159)) (node (lf 135804653068439) (lf 9371810780636921724982) (lf 135804653068439) (lf 135804653068439)) (node (lf 69826975031351) (lf 138004279394374) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 15101075613) (lf 109964249595944) (lf 1153055657374416952) (lf 15101075613)) (node (lf 16980091053) (lf 117653515862046) (lf 16980091053) (lf 16980091053)) (node (lf 6510338079) (lf 972862740790706184) (lf 6510338079) (lf 6510338079)) (node (lf 17249050817) (lf 1152998479547695112) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 1204363) (lf 3178821) (lf 7231952416195958210572) (lf 1204363)) (node (lf 1062944631225090188) (lf 1135012667535679552) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 128107132035269) (lf 963870381587218472) (lf 128107132035269) (lf 128107132035269)) (node (lf 7047274535) (lf 1130522263658627092) (lf 7047274535) (lf 7047274535))) (node (node (lf 13624270987) (lf 3187075) (lf 9002758786880050085908) (lf 13624270987)) (node (lf 99517816152213) (lf 139646432690192) (lf 99517816152213) (lf 99517816152213)) (node (lf 15101206733) (lf 7379508373079091216430) (lf 15101206733) (lf 15101206733)) (node (lf 17114718443) (lf 1071947981182058534) (lf 17114718443) (lf 17114718443))) (node (node (lf 1237015) (lf 918841536836894748) (lf 936838887815823396) (lf 1237015)) (node (lf 105565532897460) (lf 1135030259721961488) (lf 105565532897460) (lf 105565532897460)) (node (lf 729161) (lf 7527172407557188288576) (lf 729161) (lf 729161)) (node (lf 7986913337) (lf 1062963871671484496) (lf 7986913337) (lf 7986913337))) (node (node (lf 88255274414891845003001860) (lf 878301994438541356) (lf 972891874627551302) (lf 88255274414891845003001860)) (node (lf 12819292335) (lf 864786790262095902) (lf 12819292335) (lf 12819292335)) (node (lf 1585320401457315920) (lf 698139315498287116) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3178761) (lf 8559964864919107715080) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4630814725) (lf 3457357) (lf 6051198666989325418510) (lf 4630814725)) (node (lf 131403384971407) (lf 1144024269602144328) (lf 131403384971407) (lf 131403384971407)) (node (lf 1679563) (lf 1135019264605519912) (lf 1679563) (lf 1679563)) (node (lf 13282128667113555558440) (lf 1130517865746268182) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 112711552835717) (lf 89620666875920) (lf 7674584207470803320854) (lf 112711552835717)) (node (lf 31339772698647) (lf 900814488306286608) (lf 31339772698647) (lf 31339772698647)) (node (lf 14564352197) (lf 9298059828740921819182) (lf 14564352197) (lf 14564352197)) (node (lf 140753462198504) (lf 1071957876786708536) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 3825393685) (lf 95662008287262) (lf 1153040262869221412) (lf 3825393685)) (node (lf 1548459) (lf 7379472334386467536924) (lf 1548459) (lf 1548459)) (node (lf 2056413) (lf 9371909869724328706120) (lf 2056413) (lf 2056413)) (node (lf 2056427) (lf 140751985139800) (lf 2056427) (lf 2056427))) (node (node (lf 127005338427527) (lf 878300895061114926) (lf 1153052360450097232) (lf 127005338427527)) (node (lf 581699) (lf 1008906378532012062) (lf 581699) (lf 581699)) (node (lf 942181) (lf 1130522263121756172) (lf 942181) (lf 942181)) (node (lf 3490073) (lf 7969822176946659196936) (lf 3490073) (lf 3490073)))) (node (node (node (lf 2617368583) (lf 3318163) (lf 8560027918612425900046) (lf 2617368583)) (node (lf 4362461201) (lf 1144031966183538774) (lf 4362461201) (lf 4362461201)) (node (lf 112713566560397) (lf 9371729710346070769708) (lf 112713566560397) (lf 112713566560397)) (node (lf 13429720636300764741676) (lf 1130511269615927332) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 95667109314694) (lf 105564055535632) (lf 7969930271034297679894) (lf 95667109314694)) (node (lf 135802102669463) (lf 864790088797028368) (lf 135802102669463) (lf 135802102669463)) (node (lf 1098999269451923604) (lf 9371810779537410097204) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 16980549875) (lf 1062957274601717828) (lf 16980549875) (lf 16980549875))) (node (node (lf 1269899) (lf 123156241842206) (lf 7674728341350577111096) (lf 1269899)) (node (lf 4362575901) (lf 7896107269240841109532) (lf 4362575901) (lf 4362575901)) (node (lf 8389369933) (lf 698139315229851656) (lf 8389369933) (lf 8389369933)) (node (lf 14093884496544365527102) (lf 1108015261108060268) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 3825541157) (lf 864790088998453300) (lf 3825541157) (lf 3825541157)) (node (lf 13490495621) (lf 1144031961552699422) (lf 13490495621) (lf 13490495621)) (node (lf 1925315) (lf 1130493675953225742) (lf 1925315) (lf 1925315)) (node (lf 3227941) (lf 8560226073697495678984) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 155659) (lf 3408183) (lf 7674521151578461880332) (lf 155659)) (node (lf 7315234853) (lf 1135007169977540662) (lf 7315234853) (lf 7315234853)) (node (lf 57729796874309) (lf 1135002771930857512) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638241445) (lf 698140415546802196) (lf 15638241445) (lf 15638241445))) (node (node (lf 109960357789828) (lf 3162479) (lf 9076861011850404134926) (lf 109960357789828)) (node (lf 31339638579237) (lf 1144000075715018768) (lf 31339638579237) (lf 31339638579237)) (node (lf 1071978771065159822) (lf 7896125292435443646508) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 1648378493627318318) (lf 882796796832153638) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 7748434236364146507923) (lf 89620666974236) (lf 7674674287159932289060) (lf 7748434236364146507923)) (node (lf 466999) (lf 918844280247222288) (lf 466999) (lf 466999)) (node (lf 1108004270019068054) (lf 9298059833138968330294) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 140204310323415) (lf 138004682096710) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 15033958556) (lf 123156241842216) (lf 140750642266180) (lf 15033958556)) (node (lf 4362592303) (lf 783720896249823262) (lf 4362592303) (lf 4362592303)) (node (lf 15101321431) (lf 1062934733338279944) (lf 15101321431) (lf 15101321431)) (node (lf 3162371) (lf 1152999579059339272) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1597587) (lf 3342661) (lf 7969876222341210996748) (lf 1597587)) (node (lf 3154468903) (lf 918844280247222307) (lf 3154468903) (lf 3154468903)) (node (lf 128106595131529) (lf 900825483422728232) (lf 128106595131529) (lf 128106595131529)) (node (lf 7986798663) (lf 1130533258775068692) (lf 7986798663) (lf 7986798663))) (node (node (lf 42333143932939) (lf 3416479) (lf 882786895523250196) (lf 42333143932939)) (node (lf 101716973625493) (lf 100059182333968) (lf 101716973625493) (lf 101716973625493)) (node (lf 1843409) (lf 9371756733043346669614) (lf 1843409) (lf 1843409)) (node (lf 17114718383) (lf 1130538757541249062) (lf 17114718383) (lf 17114718383))) (node (node (lf 5838725143) (lf 1134996726765027356) (lf 1098968476817080356) (lf 5838725143)) (node (lf 516157) (lf 774704900767727644) (lf 516157) (lf 516157)) (node (lf 15101272265) (lf 9371846814931498893376) (lf 15101272265) (lf 15101272265)) (node (lf 7852597337) (lf 1098992668690514000) (lf 7852597337) (lf 7852597337))) (node (node (lf 810742502000967812) (lf 900827139401121836) (lf 1044953867785797702) (lf 810742502000967812)) (node (lf 4362592313) (lf 1008901980485435422) (lf 4362592313) (lf 4362592313)) (node (lf 17248821471) (lf 1130493675819008012) (lf 17248821471) (lf 17248821471)) (node (lf 3326217) (lf 7674584199774221926408) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13221568645) (lf 3359063) (lf 6789077437138304417806) (lf 13221568645)) (node (lf 131404458745999) (lf 1008918479804039244) (lf 131404458745999) (lf 131404458745999)) (node (lf 1679437) (lf 1144031961552699432) (lf 1679437) (lf 1679437)) (node (lf 7449976939) (lf 1062934734277804054) (lf 7449976939) (lf 7449976939))) (node (node (lf 918828891447050372) (lf 4496539664) (lf 6789149499130388987926) (lf 918828891447050372)) (node (lf 93694038668630720082395158) (lf 1135001672419213328) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14832836805) (lf 8265105211006091182126) (lf 14832836805) (lf 14832836805)) (node (lf 140753327947984) (lf 1107986673805738040) (lf 140753327947984) (lf 140753327947984))) (node (node (lf 5973155863) (lf 107214463729694) (lf 9076861023945032040484) (lf 5973155863)) (node (lf 1564843) (lf 9371720694350722990108) (lf 1564843) (lf 1564843)) (node (lf 2056415) (lf 8265105227498765598796) (lf 2056415) (lf 2056415)) (node (lf 14020088513050675216444) (lf 1071984265065775208) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1035927981061849222) (lf 878307492130979886) (lf 9076861052532334362712) (lf 1035927981061849222)) (node (lf 1663171) (lf 918839882200645662) (lf 1663171) (lf 1663171)) (node (lf 843811) (lf 1130533258238197772) (lf 843811) (lf 843811)) (node (lf 3440925) (lf 9076626821371245559816) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4765048839) (lf 3473761) (lf 1153011674090078222) (lf 4765048839)) (node (lf 4362412049) (lf 1144037461594194016) (lf 4362412049) (lf 4362412049)) (node (lf 130306960629957) (lf 8264952087519248678956) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104127639757) (lf 1130517866685792292) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1140973577) (lf 109964249595920) (lf 8560262110191096102934) (lf 1140973577)) (node (lf 105015642742935) (lf 1008905279020367888) (lf 105015642742935) (lf 105015642742935)) (node (lf 48934106488855) (lf 9298059832039456702516) (lf 48934106488855) (lf 48934106488855)) (node (lf 16980549813) (lf 1098986071620747332) (lf 16980549813) (lf 16980549813))) (node (node (lf 10478164998020038606868) (lf 138551552344094) (lf 972878680487936056) (lf 10478164998020038606868)) (node (lf 8389107765) (lf 7896125283639350624284) (lf 8389107765) (lf 8389107765)) (node (lf 15101305037) (lf 738675560167014408) (lf 15101305037) (lf 15101305037)) (node (lf 9445881521099734106334) (lf 1099009161364930670) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 57728185999397) (lf 963869287243235380) (lf 57728185999397) (lf 57728185999397)) (node (lf 12027664485213765386246) (lf 783720896249823272) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1597603) (lf 882790748645785614) (lf 1597603) (lf 1597603)) (node (lf 3211559) (lf 8560262102494514708488) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1138821) (lf 3350935) (lf 738667309400621068) (lf 1138821)) (node (lf 95119232770189) (lf 900825483422752832) (lf 95119232770189) (lf 95119232770189)) (node (lf 57729259970569) (lf 918833285130780712) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443547845) (lf 1130494775867523092) (lf 16443547845) (lf 16443547845))) (node (node (lf 13422895236) (lf 3342703) (lf 1153003977911222292) (lf 13422895236)) (node (lf 64324987297813) (lf 98959536406544) (lf 64324987297813) (lf 64324987297813)) (node (lf 53331750395977) (lf 8265105209906579554348) (lf 53331750395977) (lf 53331750395977)) (node (lf 1958123) (lf 936839992360697894) (lf 1958123) (lf 1958123))) (node (node (lf 10182836931262867980292) (lf 878297595318222876) (lf 882795691616272420) (lf 10182836931262867980292)) (node (lf 3825639465) (lf 1144024264971190288) (lf 3825639465) (lf 3825639465)) (node (lf 6510288983) (lf 9298077847537477845046) (lf 6510288983) (lf 6510288983)) (node (lf 1144050111280365782) (lf 138005219033158) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 319523) (lf 138551552344104) (lf 1153035866970128452) (lf 319523)) (node (lf 4228309023) (lf 900814488306286622) (lf 4228309023) (lf 4228309023)) (node (lf 17114587351) (lf 1098963530357309448) (lf 17114587351) (lf 17114587351)) (node (lf 3293443) (lf 6789068426640514777096) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1409359877) (lf 3293511) (lf 1062926485121712140) (lf 1409359877)) (node (lf 7449468967) (lf 963880277192015939) (lf 7449468967) (lf 7449468967)) (node (lf 128107668906121) (lf 1144019866924613672) (lf 128107668906121) (lf 128107668906121)) (node (lf 16577798375) (lf 140747891441684) (lf 16577798375) (lf 16577798375))) (node (node (lf 42334217805837) (lf 3539325) (lf 1153035863748902932) (lf 42334217805837)) (node (lf 6936804533563976614036) (lf 117653515862032) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 15101206729) (lf 9297978763947629002798) (lf 15101206729) (lf 15101206729)) (node (lf 17248936169) (lf 101165472202808) (lf 17248936169) (lf 17248936169))) (node (node (lf 118209782145171) (lf 1144021518205829148) (lf 8707800041680603316260) (lf 118209782145171)) (node (lf 516147) (lf 900805692213231644) (lf 516147) (lf 516147)) (node (lf 761931) (lf 9298122889031309770816) (lf 761931) (lf 761931)) (node (lf 1693418338862694456) (lf 140754334384208) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 8412526040113556504708) (lf 963864884029186092) (lf 140753058463814) (lf 8412526040113556504708)) (node (lf 17248559295) (lf 900818886352863262) (lf 17248559295) (lf 17248559295)) (node (lf 17248821469) (lf 1130504670935449612) (lf 17248821469) (lf 17248821469)) (node (lf 3162383) (lf 6789149491433807593480) (lf 3162383) (lf 3162383)))) (node (node (node (lf 11074183301) (lf 3490135) (lf 9076473702282449567758) (lf 11074183301)) (node (lf 1071961176664260750) (lf 1144026466477916236) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 59928551661581) (lf 6641611587432091074604) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943819) (lf 1130538756467507222) (lf 16040943819) (lf 16040943819))) (node (node (lf 1171471) (lf 94562496643088) (lf 7674674279463350894614) (lf 1171471)) (node (lf 93696104730989123407757334) (lf 864786790262095888) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14564237461) (lf 9371954891426951331886) (lf 14564237461) (lf 14564237461)) (node (lf 16443662515) (lf 107762541969476) (lf 16443662515) (lf 16443662515))) (node (node (lf 5973155849) (lf 107215269134366) (lf 7674674288259443916838) (lf 5973155849)) (node (lf 1466523) (lf 8264925057125391384604) (lf 1466523) (lf 1466523)) (node (lf 1728667) (lf 9372081008709192351820) (lf 1728667) (lf 1728667)) (node (lf 9445872513900345131196) (lf 1108013062084804712) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 22542605918217) (lf 1008913530592428078) (lf 1153056760375722092) (lf 22542605918217)) (node (lf 11953832472922519257092) (lf 1008916274136809502) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1990885) (lf 1130537656284774412) (lf 1990885) (lf 1990885)) (node (lf 3359007) (lf 7969876220142187741192) (lf 3359007) (lf 3359007)))) (node (node (node (lf 10134610055) (lf 3162467) (lf 7969822180245194080270) (lf 10134610055)) (node (lf 1369129474045837328) (lf 1144052856904466556) (lf 1369129474045837328) (lf 1369129474045837328)) (node (lf 8117504253868195217548) (lf 7896026213243641315372) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906676941) (lf 1130531060825522212) (lf 15906676941) (lf 15906676941))) (node (node (lf 44531361882121) (lf 117660831105040) (lf 1153056754604359702) (lf 44531361882121)) (node (lf 9076653869361651925158) (lf 900819985864507408) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 103366625961301253300994070) (lf 9371864822732938641460) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 8523800691) (lf 140750642962500) (lf 8523800691) (lf 8523800691))) (node (node (lf 12684861581) (lf 94568939094056) (lf 8707800052675719594040) (lf 12684861581)) (node (lf 12953559221) (lf 9372080982320913285148) (lf 12953559221) (lf 12953559221)) (node (lf 2072797) (lf 828747552714588168) (lf 2072797) (lf 2072797)) (node (lf 9408965512754617893054) (lf 140753864188020) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 7046766601) (lf 1008905279020490804) (lf 7046766601) (lf 7046766601)) (node (lf 1646665) (lf 900814488306286632) (lf 1646665) (lf 1646665)) (node (lf 7852597349) (lf 936833944174329870) (lf 7852597349) (lf 7852597349)) (node (lf 3391789) (lf 9076861008551869251592) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1138823) (lf 3473729) (lf 8781388846397831544844) (lf 1138823)) (node (lf 130304812884133) (lf 963875879145463872) (lf 130304812884133) (lf 130304812884133)) (node (lf 57730333745161) (lf 1144013269854748712) (lf 57730333745161) (lf 57730333745161)) (node (lf 1892455) (lf 85222083837972) (lf 1892455) (lf 1892455))) (node (node (lf 9597722763) (lf 3408249) (lf 7674584206371291693076) (lf 9597722763)) (node (lf 93091568025198314593222676) (lf 112155286552592) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 12396644407632368042000) (lf 9371954890327439704108) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 16040911023) (lf 1044926383417786406) (lf 16040911023) (lf 16040911023))) (node (node (lf 99516339626117) (lf 864776894858919964) (lf 8781532974780047196196) (lf 99516339626117)) (node (lf 532537) (lf 1144026463994478608) (lf 532537) (lf 532537)) (node (lf 729175) (lf 9371909859828724056118) (lf 729175) (lf 729175)) (node (lf 1144050110474928310) (lf 972891879123910736) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 1466531) (lf 878297596391964716) (lf 1153049061109858372) (lf 1466531)) (node (lf 8523341855) (lf 1135001672419213342) (lf 8523341855) (lf 8523341855)) (node (lf 12986944728738600517712) (lf 140747891343368) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3449251) (lf 6789077433839769534472) (lf 3449251) (lf 3449251)))) (node (node (node (lf 2483134469) (lf 3424585) (lf 8560262104693537964044) (lf 2483134469)) (node (lf 61026049810471) (lf 1135017065582231619) (lf 61026049810471) (lf 61026049810471)) (node (lf 1044953874296242312) (lf 1135017065582231592) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 16577781927) (lf 1130504671606538262) (lf 16577781927) (lf 16577781927))) (node (node (lf 95118293049483) (lf 3441023) (lf 6125057705276382412822) (lf 95118293049483)) (node (lf 9002857884217955877012) (lf 783720896249823248) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1728659) (lf 8265006131814288850990) (lf 1728659) (lf 1728659)) (node (lf 15906709713) (lf 1044936279022436408) (lf 15906709713) (lf 15906709713))) (node (node (lf 117659959222418) (lf 94568939094046) (lf 1153035864822644772) (lf 117659959222418)) (node (lf 417819) (lf 1144000075715117084) (lf 417819) (lf 417819)) (node (lf 104576584825608356753915930) (lf 9298077857433082495048) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1040507) (lf 1130533263338471512) (lf 1040507) (lf 1040507))) (node (node (lf 88859811120682653817520134) (lf 1135014320024813612) (lf 9076770976141740277840) (lf 88859811120682653817520134)) (node (lf 17248559289) (lf 1144013269854748702) (lf 17248559289) (lf 17248559289)) (node (lf 17248821457) (lf 137998105100300) (lf 17248821457) (lf 17248821457)) (node (lf 3178773) (lf 1153012773199069192) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1006706695) (lf 3440987) (lf 7231862345302922264590) (lf 1006706695)) (node (lf 4362461229) (lf 1135024764781297750) (lf 4362461229) (lf 4362461229)) (node (lf 100344827939109294114947084) (lf 7527055302971760164908) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 68726792478797) (lf 1130494776941264932) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 9961448981879765196810) (lf 98966985670672) (lf 1153022669743390742) (lf 9961448981879765196810)) (node (lf 105015777091751) (lf 1008901980485435408) (lf 105015777091751) (lf 105015777091751)) (node (lf 1098999269854691524) (lf 8264961099116549947444) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 9224480056519836713138) (lf 972885282054144068) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 237595) (lf 112155286855710) (lf 1153035864956862502) (lf 237595)) (node (lf 9224227824150015983770) (lf 7379517370382741323804) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1810525) (lf 9372081019704308629600) (lf 1810525) (lf 1810525)) (node (lf 2089087) (lf 1130534364192292972) (lf 2089087) (lf 2089087))) (node (node (lf 7046766631) (lf 1144009973803499566) (lf 7046766631) (lf 7046766631)) (node (lf 13758963909) (lf 1135019264605519902) (lf 13758963909) (lf 13758963909)) (node (lf 1990887) (lf 140754333827084) (lf 1990887) (lf 1990887)) (node (lf 3490079) (lf 972852292208869384) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1122313) (lf 3211625) (lf 972855590743752718) (lf 1122313)) (node (lf 12282405043) (lf 783712100156669968) (lf 12282405043) (lf 12282405043)) (node (lf 16040730827) (lf 7527136367765052981292) (lf 16040730827) (lf 16040730827)) (node (lf 15906480301) (lf 1130534359360454692) (lf 15906480301) (lf 15906480301))) (node (node (lf 1204243) (lf 138549404860432) (lf 7674593222366639472676) (lf 1204243)) (node (lf 35737953558581) (lf 1135007169977434128) (lf 35737953558581) (lf 35737953558581)) (node (lf 119311441748119) (lf 9371954894725486215220) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986798679) (lf 118757658394694) (lf 7986798679) (lf 7986798679))) (node (node (lf 10551960965571011592206) (lf 100066497314856) (lf 9076770962947600744504) (lf 10551960965571011592206)) (node (lf 12685058221) (lf 100059182333982) (lf 12685058221) (lf 12685058221)) (node (lf 16980353181) (lf 85221278531592) (lf 16980353181) (lf 16980353181)) (node (lf 17249067233) (lf 6789032397843495747592) (lf 17249067233) (lf 17249067233))) (node (node (lf 11611234443) (lf 1144021519816441908) (lf 11611234443) (lf 11611234443)) (node (lf 40136939708425) (lf 1144008871808172072) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315693637) (lf 1130531059349127182) (lf 7315693637) (lf 7315693637)) (node (lf 3244337) (lf 639588117598289932) (lf 3244337) (lf 3244337)))))) (node (node (node (node (node (lf 286725) (lf 3424565) (lf 6789068428839538032652) (lf 286725)) (node (lf 1417261) (lf 1008906383028650038) (lf 1417261) (lf 1417261)) (node (lf 48933166964745) (lf 918829986595848232) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906709733) (lf 1130537656418992142) (lf 15906709733) (lf 15906709733))) (node (node (lf 4899282953) (lf 3195245) (lf 1153035863346249742) (lf 4899282953)) (node (lf 16308920467) (lf 963856087935844368) (lf 16308920467) (lf 16308920467)) (node (lf 130856783577290) (lf 8265042159511796252716) (lf 130856783577290) (lf 130856783577290)) (node (lf 9298226494919463764140) (lf 140754334023716) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 12013723795) (lf 139651063988240) (lf 1153012775078117412) (lf 12013723795)) (node (lf 4362543159) (lf 1008911876090232848) (lf 4362543159) (lf 4362543159)) (node (lf 1108007568621101266) (lf 7527172402059630149686) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 140204310421719) (lf 129752774836294) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1573020) (lf 112161125400616) (lf 936856480001867844) (lf 1573020)) (node (lf 16980091037) (lf 123151745089566) (lf 16980091037) (lf 16980091037)) (node (lf 8523604055) (lf 1130522262853320712) (lf 8523604055) (lf 8523604055)) (node (lf 141304224555201) (lf 6789041405042750504968) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 1335435) (lf 3195205) (lf 7674674273965792755724) (lf 1335435)) (node (lf 1062952877763674252) (lf 1135014321366990912) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 114912455598217) (lf 1008906378532012072) (lf 114912455598217) (lf 114912455598217)) (node (lf 7986864231) (lf 1044920335634071572) (lf 7986864231) (lf 7986864231))) (node (node (lf 7453250302387237781643) (lf 3219847) (lf 7674674278363839266836) (lf 7453250302387237781643)) (node (lf 134702322573477) (lf 94560953106448) (lf 134702322573477) (lf 134702322573477)) (node (lf 1712333) (lf 7896017207143898185774) (lf 1712333) (lf 1712333)) (node (lf 16040943791) (lf 1130534359494672422) (lf 16040943791) (lf 16040943791))) (node (node (lf 2080563219) (lf 963856087936163868) (lf 972867685371658276) (lf 2080563219)) (node (lf 12416630964) (lf 1144037459110920208) (lf 12416630964) (lf 12416630964)) (node (lf 15101272279) (lf 7896107289032050409536) (lf 15101272279) (lf 15101272279)) (node (lf 7986815065) (lf 1130533262801600592) (lf 7986815065) (lf 7986815065))) (node (node (lf 88255274414894044026257412) (lf 864785697394393132) (lf 1044949469739221062) (lf 88255274414894044026257412)) (node (lf 17114325175) (lf 900815587817930782) (lf 17114325175) (lf 17114325175)) (node (lf 1585320401323098192) (lf 1130484879725854732) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3211529) (lf 1153003977105915912) (lf 3211529) (lf 3211529)))) (node (node (node (lf 9463472261) (lf 3178833) (lf 7674512145478718750734) (lf 9463472261)) (node (lf 105015105872015) (lf 963882476215304259) (lf 105015105872015) (lf 105015105872015)) (node (lf 15772262603) (lf 1144026463994478632) (lf 15772262603) (lf 15772262603)) (node (lf 15638257865) (lf 972862741730230294) (lf 15638257865) (lf 15638257865))) (node (node (lf 112711552966797) (lf 85766403489808) (lf 8560027923010472411158) (lf 112711552966797)) (node (lf 65424767508519) (lf 918828887084204048) (lf 65424767508519) (lf 65424767508519)) (node (lf 16443449555) (lf 8265060175009817395246) (lf 16443449555) (lf 16443449555)) (node (lf 130857723298000) (lf 1130534360702631992) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 5972877333) (lf 107214061027358) (lf 8707908128071660404772) (lf 5972877333)) (node (lf 1548443) (lf 7527046286976412385308) (lf 1548443) (lf 1548443)) (node (lf 1810587) (lf 9298167929425630068808) (lf 1810587) (lf 1810587)) (node (lf 2072701) (lf 140754334449752) (lf 2072701) (lf 2072701))) (node (node (lf 819750800901554310) (lf 819750800632234030) (lf 8707908156658962727000) (lf 819750800901554310)) (node (lf 614467) (lf 1135007169977434142) (lf 614467) (lf 614467)) (node (lf 827459) (lf 1044920335097200652) (lf 827459) (lf 827459)) (node (lf 3522841) (lf 8560117987306438590472) (lf 3522841) (lf 3522841)))) (node (node (node (lf 4764852231) (lf 3375457) (lf 8707601871202370748430) (lf 4764852231)) (node (lf 4362444841) (lf 1135030262339436640) (lf 4362444841) (lf 4362444841)) (node (lf 130306155323589) (lf 7379508371979579588652) (lf 130306155323589) (lf 130306155323589)) (node (lf 16980484331) (lf 90170355925028) (lf 16980484331) (lf 16980484331))) (node (node (lf 9346855575561) (lf 105557613084688) (lf 8560226081394077073430) (lf 9346855575561)) (node (lf 100617327796375) (lf 900818886352863248) (lf 100617327796375) (lf 100617327796375)) (node (lf 1098999269854576788) (lf 7527172400960118521908) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 139104664576181) (lf 1130533261996294212) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1286173) (lf 123151745310750) (lf 8707746009480191049784) (lf 1286173)) (node (lf 8389140541) (lf 8265042150715703230492) (lf 8389140541) (lf 8389140541)) (node (lf 6241755165) (lf 1130484879457419272) (lf 6241755165) (lf 6241755165)) (node (lf 115457101795695841518534718) (lf 1108015258960576620) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 2751766537) (lf 900827139937992756) (lf 2751766537) (lf 2751766537)) (node (lf 15369609413) (lf 1135030259721961502) (lf 15369609413) (lf 15369609413)) (node (lf 1925283) (lf 747682759824424974) (lf 1925283) (lf 1925283)) (node (lf 3309861) (lf 8707800026287440527368) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 286731) (lf 3424567) (lf 6125057699778824273932) (lf 286731)) (node (lf 7315234829) (lf 1144014371850010678) (lf 7315234829) (lf 7315234829)) (node (lf 44535120437257) (lf 1144009971319816232) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443613413) (lf 738675560972320788) (lf 16443613413) (lf 16443613413))) (node (node (lf 109960357789828) (lf 3211631) (lf 6789077440436839301140) (lf 109960357789828)) (node (lf 31339638464533) (lf 2684600336) (lf 31339638464533) (lf 31339638464533)) (node (lf 130856783577230) (lf 8265060173910305767468) (lf 130856783577230) (lf 130856783577230)) (node (lf 1648386740300103726) (lf 1130511269750145062) (lf 1648386740300103726) (lf 1648386740300103726))) (node (node (lf 1220629) (lf 107212853018652) (lf 8560118002699601379364) (lf 1220629)) (node (lf 35737953542185) (lf 963880277192015888) (lf 35737953542185) (lf 35737953542185)) (node (lf 1108007568621101206) (lf 9371846809433940754486) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 140204310323383) (lf 134150821412934) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1835200) (lf 123151745310760) (lf 7969930296323065118788) (lf 1835200)) (node (lf 4362592287) (lf 810742494416699422) (lf 4362592287) (lf 4362592287)) (node (lf 1843423) (lf 1130533257969762312) (lf 1843423) (lf 1843423)) (node (lf 3187075) (lf 5534689829625983565832) (lf 3187075) (lf 3187075)))) (node (node (node (lf 7158066364012550996100) (lf 3162439) (lf 1153029266142167052) (lf 7158066364012550996100)) (node (lf 3154468879) (lf 918844280247222339) (lf 3154468879) (lf 3154468879)) (node (lf 128107668971721) (lf 918839882200645672) (lf 128107668971721) (lf 128107668971721)) (node (lf 7986798631) (lf 1071941933398343700) (lf 7986798631) (lf 7986798631))) (node (node (lf 24740957921293) (lf 3441021) (lf 9002893894868871446548) (lf 24740957921293)) (node (lf 134702591025317) (lf 105557411561488) (lf 134702591025317) (lf 134702591025317)) (node (lf 123709085556937) (lf 7379517380278345973806) (lf 123709085556937) (lf 123709085556937)) (node (lf 16040960233) (lf 140754334040102) (lf 16040960233) (lf 16040960233))) (node (node (lf 5838659591) (lf 1134992876326379548) (lf 1107975676206039076) (lf 5838659591)) (node (lf 499763) (lf 900805692213149724) (lf 499763) (lf 499763)) (node (lf 123159866687688) (lf 7896125303430559924288) (lf 123159866687688) (lf 123159866687688)) (node (lf 7852597305) (lf 1130537660848177232) (lf 7852597305) (lf 7852597305))) (node (node (lf 1026919682631049378) (lf 918828887084204067) (lf 1062968266563715142) (lf 1026919682631049378)) (node (lf 1441187619047702584) (lf 1135002771930857502) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 123709890961617) (lf 747682759690207244) (lf 123709890961617) (lf 123709890961617)) (node (lf 3178765) (lf 7969732104954111623176) (lf 3178765) (lf 3178765)))) (node (node (node (lf 10000375941) (lf 3408215) (lf 675618014128947214) (lf 10000375941)) (node (lf 855780147877691534) (lf 1135019267223158860) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 59928820162629) (lf 1135030259721961512) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040960235) (lf 1071941933532561430) (lf 16040960235) (lf 16040960235))) (node (node (lf 918828892453707914) (lf 13086474256) (lf 9076545764274534137878) (lf 918828892453707914)) (node (lf 93696104730989123407855654) (lf 1144008871808172048) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16443482329) (lf 9298122879135705120814) (lf 16443482329) (lf 16443482329)) (node (lf 1990771) (lf 1130538758749208632) (lf 1990771) (lf 1990771))) (node (node (lf 3825377289) (lf 100066497314846) (lf 1153051257985663012) (lf 3825377289)) (node (lf 1564827) (lf 6641611578635998052380) (lf 1564827) (lf 1564827)) (node (lf 1826971) (lf 9298122895628379537484) (lf 1826971) (lf 1826971)) (node (lf 14020088513050138345532) (lf 1130534363923857512) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 8486322024707295297670) (lf 918829992434565166) (lf 9076861061328427384936) (lf 8486322024707295297670)) (node (lf 1728707) (lf 963875879145439262) (lf 1728707) (lf 1728707)) (node (lf 106994141370981130044981282) (lf 1071941932861472780) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3473693) (lf 1153022668803866632) (lf 3473693) (lf 3473693)))) (node (node (node (lf 9597689991) (lf 3490145) (lf 7674593210272011567118) (lf 9597689991)) (node (lf 1369129474180087848) (lf 1144037459110920259) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 121509793800333) (lf 9371756731943835041836) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104127639725) (lf 972867689868099620) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 44531361898505) (lf 112155286855696) (lf 1153040261929697302) (lf 44531361898505)) (node (lf 135802505322663) (lf 1135006070465789968) (lf 135802505322663) (lf 135802505322663)) (node (lf 65426915254295) (lf 9371846808334429126708) (lf 65426915254295) (lf 65426915254295)) (node (lf 16443547829) (lf 1130537660042870852) (lf 16443547829) (lf 16443547829))) (node (node (lf 10478164998020038606860) (lf 139648916504606) (lf 1107986671322316856) (lf 10478164998020038606860)) (node (lf 4094009373) (lf 9371864809538799108124) (lf 4094009373) (lf 4094009373)) (node (lf 16980386013) (lf 1130493675550572552) (lf 16980386013) (lf 16980386013)) (node (lf 9445881521099734106302) (lf 1108016360619688046) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 57727112224777) (lf 963869282075697204) (lf 57727112224777) (lf 57727112224777)) (node (lf 12027736542807803314182) (lf 810742494416699432) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 8929278100447367282850) (lf 1130511268139532302) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3227943) (lf 8707836055084459556872) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1204357) (lf 3375425) (lf 7674584201973245181964) (lf 1204357)) (node (lf 130303739125925) (lf 900827140743299136) (lf 130303739125925) (lf 130303739125925)) (node (lf 57730333810761) (lf 963869282075574312) (lf 57730333810761) (lf 57730333810761)) (node (lf 16443547813) (lf 1130504671472320532) (lf 16443547813) (lf 16443547813))) (node (node (lf 1138699) (lf 3482023) (lf 6125057704176870785044) (lf 1138699)) (node (lf 93089501971846011145191444) (lf 100059182252048) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 44535388905489) (lf 9298122878036193493036) (lf 44535388905489) (lf 44535388905489)) (node (lf 16040943791) (lf 1130517866820010022) (lf 16040943791) (lf 16040943791))) (node (node (lf 99516339626131) (lf 810737553593761820) (lf 7674728330355460833316) (lf 99516339626131)) (node (lf 3825639465) (lf 963882476215304208) (lf 3825639465) (lf 3825639465)) (node (lf 6510288983) (lf 9371864823832450269238) (lf 6510288983) (lf 6510288983)) (node (lf 1144050111280365750) (lf 17181139014) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 1351843) (lf 139648916504616) (lf 8560262135479863541828) (lf 1351843)) (node (lf 8523341879) (lf 918828887084204062) (lf 8523341879) (lf 8523341879)) (node (lf 2089183) (lf 1130537656016338952) (lf 2089183) (lf 2089183)) (node (lf 3326211) (lf 7674512142180183867400) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2483101701) (lf 3342663) (lf 7969930265536739541004) (lf 2483101701)) (node (lf 4228243471) (lf 963880284506996808) (lf 4228243471) (lf 4228243471)) (node (lf 1044953874766045380) (lf 918844280247222312) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 15638257831) (lf 140754333892628) (lf 15638257831) (lf 15638257831))) (node (node (lf 80999653353768227677749252) (lf 3359103) (lf 1153040261795479572) (lf 80999653353768227677749252)) (node (lf 9002857885867424759972) (lf 123151745089552) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5839151123) (lf 9371765740242601426990) (lf 5839151123) (lf 5839151123)) (node (lf 16040927441) (lf 138001057890360) (lf 16040927441) (lf 16040927441))) (node (node (lf 118209782145159) (lf 10939072542) (lf 8781587017975575740452) (lf 118209782145159)) (node (lf 516123) (lf 918820090991149084) (lf 516123) (lf 516123)) (node (lf 761883) (lf 9371909865326282195008) (lf 761883) (lf 761883)) (node (lf 1693418338057388088) (lf 1044953871208480856) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 1368103) (lf 1008900885470511148) (lf 1108015258624950342) (lf 1368103)) (node (lf 12953559225) (lf 918833285130780702) (lf 12953559225) (lf 12953559225)) (node (lf 141302345441489) (lf 882790748511567884) (lf 141302345441489) (lf 141302345441489)) (node (lf 3211535) (lf 7674593206973476683784) (lf 3211535) (lf 3211535)))) (node (node (node (lf 13221666949) (lf 3539287) (lf 1153003977508569102) (lf 13221666949)) (node (lf 1071961176664227982) (lf 1144026463994478659) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 100344827939109294114947140) (lf 6715398563727063498796) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040943787) (lf 140747891458070) (lf 16040943787) (lf 16040943787))) (node (node (lf 25840603766799) (lf 107213926793232) (lf 7969822184643240591382) (lf 25840603766799)) (node (lf 101717107957927) (lf 900815587817930768) (lf 101717107957927) (lf 101717107957927)) (node (lf 16443449493) (lf 9372080992216517935150) (lf 16443449493) (lf 16443449493)) (node (lf 16577880275) (lf 138001863196740) (lf 16577880275) (lf 16577880275))) (node (node (lf 1261056277933637652) (lf 109955995164702) (lf 8560118003799113007142) (lf 1261056277933637652)) (node (lf 2056371) (lf 9297942725255005323292) (lf 2056371) (lf 2056371)) (node (lf 2056395) (lf 9298167937122211463254) (lf 2056395) (lf 2056395)) (node (lf 9445872513900345000124) (lf 1130538761970434152) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 57727112241189) (lf 1135002774548742190) (lf 57727112241189) (lf 57727112241189)) (node (lf 97926681079912863791333380) (lf 1135017065582231582) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876163) (lf 1107970729880502284) (lf 1876163) (lf 1876163)) (node (lf 3408159) (lf 8560172030501967134728) (lf 3408159) (lf 3408159)))) (node (node (node (lf 11208351879) (lf 3195235) (lf 9076626824669780443150) (lf 11208351879)) (node (lf 1466419) (lf 85763920461840) (lf 1466419) (lf 1466419)) (node (lf 8707854109071898132620) (lf 8264961094718503436332) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906676909) (lf 1062939682415673380) (lf 15906676909) (lf 15906676909))) (node (node (lf 5435957261) (lf 123156241842192) (lf 6789149506826970382372) (lf 5435957261)) (node (lf 9076653869361651925142) (lf 918834384642424848) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 103367511432038939215151126) (lf 8265105214304626065460) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8523800679) (lf 140754334285892) (lf 8523800679) (lf 8523800679))) (node (node (lf 14832345229) (lf 107213926793256) (lf 9076734934150581715000) (lf 14832345229)) (node (lf 12953559213) (lf 94560953106462) (lf 12953559213) (lf 12953559213)) (node (lf 1810589) (lf 1130504670667014152) (lf 1810589) (lf 1810589)) (node (lf 17249067261) (lf 140754334679156) (lf 17249067261) (lf 17249067261))) (node (node (lf 57728185999369) (lf 1008913530995081268) (lf 57728185999369) (lf 57728185999369)) (node (lf 44535120453701) (lf 918828887084204072) (lf 44535120453701) (lf 44535120453701)) (node (lf 7047258181) (lf 1130517865209397262) (lf 7047258181) (lf 7047258181)) (node (lf 3457325) (lf 1153056753664835592) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1204359) (lf 3506497) (lf 9002749775282748817420) (lf 1204359)) (node (lf 130303739076749) (lf 1008911876090257472) (lf 130303739076749) (lf 130303739076749)) (node (lf 99135164195684672269221896) (lf 864791188308672552) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7449944167) (lf 137998641971220) (lf 7449944167) (lf 7449944167))) (node (node (lf 11476770955) (lf 3424633) (lf 8560027921910960783380) (lf 11476770955)) (node (lf 101716973740197) (lf 117653515780112) (lf 101716973740197) (lf 101716973740197)) (node (lf 1513254010118275088) (lf 9372080991117006307372) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 2089199) (lf 1130531060959739942) (lf 2089199) (lf 2089199))) (node (node (lf 10537312389) (lf 900805692213452828) (lf 9002893903664964468772) (lf 10537312389)) (node (lf 466985) (lf 1008923970718318608) (lf 466985) (lf 466985)) (node (lf 6510288969) (lf 9298167919530025418806) (lf 6510288969) (lf 6510288969)) (node (lf 9372058511608756486326) (lf 1130522267685158992) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1351717) (lf 810742501865848876) (lf 9076861041537218084932) (lf 1351717)) (node (lf 12953575607) (lf 1144008871808172062) (lf 12953575607) (lf 12953575607)) (node (lf 12986944728738600517712) (lf 140754333794312) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3514795) (lf 675614715594063880) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630618117) (lf 3457353) (lf 8707836057283482812428) (lf 4630618117)) (node (lf 61026049777679) (lf 1135017070347386952) (lf 61026049777679) (lf 61026049777679)) (node (lf 1044953874766045320) (lf 1144024264971190312) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 1108016365787996326) (lf 882790749182656534) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 112710479093899) (lf 3506559) (lf 6789140491931134230550) (lf 112710479093899)) (node (lf 9002857885867424645268) (lf 810742494416699408) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16309215443) (lf 7527172397661583638574) (lf 16309215443) (lf 16309215443)) (node (lf 17248919761) (lf 1130531062167699512) (lf 17248919761) (lf 17248919761))) (node (node (lf 963870385950048390) (lf 94562496643102) (lf 8707836070477622345764) (lf 963870385950048390)) (node (lf 94905178124558540946620442) (lf 6420241642551826022428) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1827037) (lf 9371864833728054919240) (lf 1827037) (lf 1827037)) (node (lf 2072827) (lf 1071975468972752984) (lf 2072827) (lf 2072827))) (node (node (lf 88859811120685952352403462) (lf 1144008874291871788) (lf 1153040265822011472) (lf 88859811120685952352403462)) (node (lf 1153027620231151800) (lf 900819985864507422) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 9445746397716005191888) (lf 936833944040112140) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3375385) (lf 7231952413996934955016) (lf 3375385) (lf 3375385)))) (node (node (node (lf 2617319431) (lf 3473755) (lf 738668408912248846) (lf 2617319431)) (node (lf 3154485265) (lf 1135024762163740739) (lf 3154485265) (lf 3154485265)) (node (lf 100344827939109294114897932) (lf 7895990184446622285868) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 68726792478765) (lf 828752501791981604) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 9961448981879765196806) (lf 107214463729680) (lf 936831191234428950) (lf 9961448981879765196806)) (node (lf 105015777091735) (lf 1135002771930857488) (lf 105015777091735) (lf 105015777091735)) (node (lf 990910679371776148) (lf 7379562419573154644020) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 2007157) (lf 1130522266879852612) (lf 2007157) (lf 2007157))) (node (node (lf 253979) (lf 112163272884254) (lf 1153049059096592422) (lf 253979)) (node (lf 1548349) (lf 7896026204447548293148) (lf 1548349) (lf 1548349)) (node (lf 6510321741) (lf 698134917183275016) (lf 6510321741) (lf 6510321741)) (node (lf 14093884496544902529118) (lf 1099008061853302892) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 31338833174537) (lf 1144009971319988270) (lf 31338833174537) (lf 31338833174537)) (node (lf 125907840344261) (lf 1144026463994478622) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892547) (lf 698139315632504846) (lf 1892547) (lf 1892547)) (node (lf 3522847) (lf 1044909887320539144) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1140924423) (lf 3228009) (lf 1044913185855422478) (lf 1140924423)) (node (lf 12148170899) (lf 810733698323546128) (lf 12148170899) (lf 12148170899)) (node (lf 14027415695) (lf 7896071249239915102252) (lf 14027415695) (lf 14027415695)) (node (lf 139104127590605) (lf 1098968479434702884) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1543675923) (lf 138546787147792) (lf 7969741127546529169444) (lf 1543675923)) (node (lf 3825655861) (lf 1144014369366392848) (lf 3825655861) (lf 3825655861)) (node (lf 135804653084887) (lf 9372080995515052818484) (lf 135804653084887) (lf 135804653084887)) (node (lf 7986667575) (lf 118755510911046) (lf 7986667575) (lf 7986667575))) (node (node (lf 10551960982613777399830) (lf 105564055535656) (lf 1153040264211398712) (lf 10551960982613777399830)) (node (lf 12685058205) (lf 105557411561502) (lf 12685058205) (lf 12685058205)) (node (lf 1826911) (lf 137997836664840) (lf 1826911) (lf 1826911)) (node (lf 17249067201) (lf 630578719320277000) (lf 17249067201) (lf 17249067201))) (node (node (lf 15772000427) (lf 864791188510081078) (lf 15772000427) (lf 15772000427)) (node (lf 48933703852103) (lf 810743593928343592) (lf 48933703852103) (lf 48933703852103)) (node (lf 7315693605) (lf 1062934733740933134) (lf 7315693605) (lf 7315693605)) (node (lf 3309873) (lf 7674485122781442850828) (lf 3309873) (lf 3309873)))))) (node (node (node (node (node (lf 548869) (lf 3506485) (lf 7674512144379207122956) (lf 548869)) (node (lf 59926403964965) (lf 1008906378532118582) (lf 59926403964965) (lf 59926403964965)) (node (lf 57729259986953) (lf 963865983540641832) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443580645) (lf 140747891392526) (lf 16443580645) (lf 16443580645))) (node (node (lf 79791760605864921497911300) (lf 3244397) (lf 8560262105793049591822) (lf 79791760605864921497911300)) (node (lf 8929043885775664726162) (lf 1008892084880637968) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 122059750981774) (lf 9298059827641410191404) (lf 122059750981774) (lf 122059750981774)) (node (lf 1957999) (lf 828753601303609382) (lf 1957999) (lf 1957999))) (node (node (lf 14161207443) (lf 85766403506204) (lf 7231952429390097743908) (lf 14161207443)) (node (lf 3825655849) (lf 1135012667535654928) (lf 3825655849) (lf 3825655849)) (node (lf 999917878962176150) (lf 7896107283534492270646) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 140204310421687) (lf 138004547862598) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1835164) (lf 112163272884264) (lf 972885277557702724) (lf 1835164)) (node (lf 1564735) (lf 138546786926622) (lf 1564735) (lf 1564735)) (node (lf 6376054815) (lf 1044920334828765192) (lf 6376054815) (lf 6376054815)) (node (lf 17248821441) (lf 7674485120582419595272) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1597579) (lf 3227973) (lf 8707691942095406694412) (lf 1597579)) (node (lf 1062952877763625100) (lf 1144019866924638272) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 128107668906181) (lf 1135007169977434152) (lf 128107668906181) (lf 128107668906181)) (node (lf 7449927751) (lf 1130531059751780372) (lf 7449927751) (lf 7449927751))) (node (node (lf 1155085) (lf 3375485) (lf 7969822183543728963604) (lf 1155085)) (node (lf 103916265447589) (lf 95660598951952) (lf 103916265447589) (lf 103916265447589)) (node (lf 15101206729) (lf 8264952088618760306734) (lf 15101206729) (lf 15101206729)) (node (lf 17114718439) (lf 1098969578946330662) (lf 17114718439) (lf 17114718439))) (node (node (lf 2080563207) (lf 1008892084880957468) (lf 1044925280483328036) (lf 2080563207)) (node (lf 12886417590) (lf 1144052852273938448) (lf 12886417590) (lf 12886417590)) (node (lf 14564384969) (lf 8265042170506912530496) (lf 14564384969) (lf 14564384969)) (node (lf 7986815033) (lf 1071971070926241872) (lf 7986815033) (lf 7986815033))) (node (node (lf 99517413499013) (lf 864785690951942188) (lf 1107999865461932102) (lf 99517413499013)) (node (lf 17114325167) (lf 918829986595848222) (lf 17114325167) (lf 17114325167)) (node (lf 15101321433) (lf 698140415009931276) (lf 15101321433) (lf 15101321433)) (node (lf 3227913) (lf 6125057697579801018376) (lf 3227913) (lf 3227913)))) (node (node (node (lf 10000343173) (lf 3211601) (lf 6051207674188580175886) (lf 10000343173)) (node (lf 131404458746023) (lf 963882483530252364) (lf 131404458746023) (lf 131404458746023)) (node (lf 1925323) (lf 1008923970718318632) (lf 1925323) (lf 1925323)) (node (lf 15638241481) (lf 1044920335768289302) (lf 15638241481) (lf 15638241481))) (node (node (lf 774704907278172292) (lf 107212852920336) (lf 9076536757075279380502) (lf 774704907278172292)) (node (lf 65424767508503) (lf 963864884028997648) (lf 65424767508503) (lf 65424767508503)) (node (lf 16443400389) (lf 9298077843139431333934) (lf 16443400389) (lf 16443400389)) (node (lf 140753462198480) (lf 1098979474550980664) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 3825393673) (lf 98966985670686) (lf 9076843009546522525732) (lf 3825393673)) (node (lf 2056381) (lf 7895981168451274506268) (lf 2056381) (lf 2056381)) (node (lf 1827027) (lf 9371954905720602493000) (lf 1827027) (lf 1827027)) (node (lf 14020088513050675347548) (lf 1062977065811017832) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1035927981531652258) (lf 864786796906020910) (lf 9076843038133824847960) (lf 1035927981531652258)) (node (lf 680003) (lf 1144014369366392862) (lf 680003) (lf 680003)) (node (lf 827427) (lf 1130531059214909452) (lf 827427) (lf 827427)) (node (lf 3375389) (lf 8707691939896383438856) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2617434119) (lf 3408225) (lf 9002749776382260445198) (lf 2617434119)) (node (lf 3020234769) (lf 1135030259721961539) (lf 3020234769) (lf 3020234769)) (node (lf 114912724033677) (lf 7527082324569524437036) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906726093) (lf 137999715713060) (lf 15906726093) (lf 15906726093))) (node (node (lf 1140973581) (lf 109955994902544) (lf 9076734915458884042774) (lf 1140973581)) (node (lf 135801968418983) (lf 918833285130780688) (lf 135801968418983) (lf 135801968418983)) (node (lf 1761367) (lf 7896107282434980642868) (lf 1761367) (lf 1761367)) (node (lf 16443662517) (lf 1071964473856475204) (lf 16443662517) (lf 16443662517))) (node (node (lf 10478020865789331144716) (lf 138549404860446) (lf 1153029269094957112) (lf 10478020865789331144716)) (node (lf 4094074925) (lf 9298059818845317169180) (lf 4094074925) (lf 4094074925)) (node (lf 8389369885) (lf 698140414741495816) (lf 8389369885) (lf 8389369885)) (node (lf 141304358953199) (lf 1130538762238869612) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 7046766629) (lf 918833290969448500) (lf 7046766629) (lf 7046766629)) (node (lf 13758931077) (lf 1144037459110920222) (lf 13758931077) (lf 13758931077)) (node (lf 1990851) (lf 1130494775464869902) (lf 1990851) (lf 1990851)) (node (lf 3326245) (lf 8781587002582412951560) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359035) (lf 6789140486433576091660) (lf 77978150488493595035746308)) (node (lf 59926403915789) (lf 1144014369366499382) (lf 59926403915789) (lf 59926403915789)) (node (lf 57730333745221) (lf 864790088797028392) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906676933) (lf 1130493676355878932) (lf 15906676933) (lf 15906676933))) (node (node (lf 109960357789828) (lf 3244399) (lf 7674521155976508391444) (lf 109960357789828)) (node (lf 64325255864357) (lf 94560953024528) (lf 64325255864357) (lf 64325255864357)) (node (lf 130856783528078) (lf 9298077842039919706156) (lf 130856783528078) (lf 130856783528078)) (node (lf 1648386740300070958) (lf 91269867552806) (lf 1648386740300070958) (lf 1648386740300070958))) (node (node (lf 1946329107) (lf 774708756574732316) (lf 8707691955289546227748) (lf 1946329107)) (node (lf 4362543157) (lf 1008916274136809488) (lf 4362543157) (lf 4362543157)) (node (lf 1108007568553951382) (lf 7896125297933001785398) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 140204310192311) (lf 138005084799046) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 15033958556) (lf 123158389325864) (lf 8560226106682844512324) (lf 15033958556)) (node (lf 8523358271) (lf 819749693805658142) (lf 8523358271) (lf 8523358271)) (node (lf 17114603743) (lf 1071941932593037320) (lf 17114603743) (lf 17114603743)) (node (lf 3195139) (lf 6051198663690790535176) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1089541) (lf 3211591) (lf 936825693676290060) (lf 1089541)) (node (lf 4228243495) (lf 918844288233209928) (lf 4228243495) (lf 4228243495)) (node (lf 119311039013001) (lf 963875879145439272) (lf 119311039013001) (lf 119311039013001)) (node (lf 6912794663) (lf 1130537656821645332) (lf 6912794663) (lf 6912794663))) (node (node (lf 42333143965709) (lf 3473789) (lf 972858889278636052) (lf 42333143965709)) (node (lf 134702591025301) (lf 109955994943504) (lf 134702591025301) (lf 134702591025301)) (node (lf 14027432137) (lf 7896026214343152943150) (lf 14027432137) (lf 14027432137)) (node (lf 17248936173) (lf 882806692436803640) (lf 17248936173) (lf 17248936173))) (node (node (lf 5838921751) (lf 1135014318951071772) (lf 7969930278730879074340) (lf 5838921751)) (node (lf 499739) (lf 963856087935860764) (lf 499739) (lf 499739)) (node (lf 778333) (lf 9298077853035035983936) (lf 778333) (lf 778333)) (node (lf 7852466233) (lf 1130538760359821392) (lf 7852466233) (lf 7852466233))) (node (node (lf 1026915284114751620) (lf 918828892922937388) (lf 140751984590918) (lf 1026915284114751620)) (node (lf 12953575609) (lf 1144009971319816222) (lf 12953575609) (lf 12953575609)) (node (lf 15101305049) (lf 1130494775330652172) (lf 15101305049) (lf 15101305049)) (node (lf 3195149) (lf 8560027915313891016712) (lf 3195149) (lf 3195149)))) (node (node (node (lf 11074117765) (lf 3424599) (lf 7674521152677973508110) (lf 11074117765)) (node (lf 1071961176664260774) (lf 1135019264605519939) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 44535388872717) (lf 1144037459110920232) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906726091) (lf 1130537656955863062) (lf 15906726091) (lf 15906726091))) (node (node (lf 7527046286980775231620) (lf 10939072528) (lf 1153012774138593302) (lf 7527046286980775231620)) (node (lf 93696104730989123407855638) (lf 810743593928343568) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14832836757) (lf 9371909855430677545006) (lf 14832836757) (lf 14832836757)) (node (lf 7986913395) (lf 140749837656120) (lf 7986913395) (lf 7986913395))) (node (node (lf 5972860937) (lf 107214597963806) (lf 9076870031144286797860) (lf 5972860937)) (node (lf 2056383) (lf 7379481341585722294300) (lf 2056383) (lf 2056383)) (node (lf 1728715) (lf 9371909871923351961676) (lf 1728715) (lf 1728715)) (node (lf 114852565098911132447113276) (lf 1099005862830047336) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 2751782949) (lf 918841538044854318) (lf 9076870070726705397868) (lf 2751782949)) (node (lf 1613893) (lf 918844280247222302) (lf 1613893) (lf 1613893)) (node (lf 1892581) (lf 1130534357749841932) (lf 1892581) (lf 1892581)) (node (lf 3490077) (lf 882780298453483528) (lf 3490077) (lf 3490077)))) (node (node (node (lf 10134560903) (lf 3514795) (lf 1153012773601722382) (lf 10134560903)) (node (lf 1369119578441187344) (lf 1144052854756982908) (lf 1369119578441187344) (lf 1369119578441187344)) (node (lf 130305886822541) (lf 7379517379178834346028) (lf 130305886822541) (lf 130305886822541)) (node (lf 130307900154029) (lf 1130522264732368932) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 5435957263) (lf 112163272884240) (lf 9076843001849941131286) (lf 5435957263)) (node (lf 135801968320663) (lf 1144013269854748688) (lf 135801968320663) (lf 135801968320663)) (node (lf 65426780905495) (lf 7896125296833490157620) (lf 65426780905495) (lf 65426780905495)) (node (lf 1135041812513980596) (lf 1107993270875504708) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 10537312397) (lf 139646432993310) (lf 140749836959800) (lf 10537312397)) (node (lf 8389107757) (lf 9298122869240100470812) (lf 8389107757) (lf 8389107757)) (node (lf 15101304989) (lf 747682759421771784) (lf 15101304989) (lf 15101304989)) (node (lf 9445881521099733975230) (lf 1130538762373087342) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 3825541129) (lf 963877534721294388) (lf 3825541129) (lf 3825541129)) (node (lf 98531217821732469624815622) (lf 819749693805658152) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1876069) (lf 85221681184782) (lf 1876069) (lf 1876069)) (node (lf 3309863) (lf 1153040260990173192) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1335429) (lf 3408193) (lf 7969732107153134878732) (lf 1335429)) (node (lf 130303739125901) (lf 918839882200670272) (lf 130303739125901) (lf 130303739125901)) (node (lf 48933703852041) (lf 1008905279020367912) (lf 48933703852041) (lf 48933703852041)) (node (lf 15369543845) (lf 882790749048438804) (lf 15369543845) (lf 15369543845))) (node (node (lf 1006739467) (lf 3252619) (lf 7231862348601457147924) (lf 1006739467)) (node (lf 93091568025198314593337380) (lf 105557411479568) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 53331750395921) (lf 9371909854331165917228) (lf 53331750395921) (lf 53331750395921)) (node (lf 17114718439) (lf 972868789379727398) (lf 17114718439) (lf 17114718439))) (node (node (lf 10537312403) (lf 878300893853155356) (lf 7969876235535350530084) (lf 10537312403)) (node (lf 466997) (lf 1008918473160097808) (lf 466997) (lf 466997)) (node (lf 5973401673) (lf 8265105215404137693238) (lf 5973401673) (lf 5973401673)) (node (lf 1144050111280234678) (lf 17181925446) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 1368227) (lf 139651063988264) (lf 8707836088069808390212) (lf 1368227)) (node (lf 4228243487) (lf 963864884028997662) (lf 4228243487) (lf 4228243487)) (node (lf 1843297) (lf 1107970729612066824) (lf 1843297) (lf 1843297)) (node (lf 3350935) (lf 7969660047360073564168) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630585349) (lf 3375433) (lf 8707800028486463782924) (lf 4630585349)) (node (lf 7449468943) (lf 1008916274136809539) (lf 7449468943) (lf 7449468943)) (node (lf 972891882211803272) (lf 963880277192015912) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 16577847527) (lf 738675561106538518) (lf 16577847527) (lf 16577847527))) (node (node (lf 81000833945388945089052676) (lf 3383707) (lf 9076861015148939018260) (lf 81000833945388945089052676)) (node (lf 9002857885867424759956) (lf 138546786926608) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1761491) (lf 7379562416274619760686) (lf 1761491) (lf 1761491)) (node (lf 17248936145) (lf 1130517868027969592) (lf 17248936145) (lf 17248936145))) (node (node (lf 100065692762246) (lf 4496621598) (lf 9002947946860493013028) (lf 100065692762246)) (node (lf 1007679) (lf 963856087935942684) (lf 1007679) (lf 1007679)) (node (lf 778323) (lf 7896125307828606435400) (lf 778323) (lf 778323)) (node (lf 1693417238545760312) (lf 1130531064315183192) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 30239724216359) (lf 1008913530458210348) (lf 8560262142076933308496) (lf 30239724216359)) (node (lf 141300197728441) (lf 963869282075574302) (lf 141300197728441) (lf 141300197728441)) (node (lf 15101272273) (lf 1130511268005314572) (lf 15101272273) (lf 15101272273)) (node (lf 3244303) (lf 7969741112153366380552) (lf 3244303) (lf 3244303)))) (node (node (node (lf 13221798021) (lf 3359067) (lf 6125057700878335901710) (lf 13221798021)) (node (lf 8781505959233624260750) (lf 1144026468625399884) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100344237589254090412032012) (lf 7084333445201925619756) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9224444023324234301610) (lf 140754333909014) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 81604190059559036492267526) (lf 95668450738192) (lf 8560117995003019984918) (lf 81604190059559036492267526)) (node (lf 101717107957911) (lf 918829986595848208) (lf 101717107957911) (lf 101717107957911)) (node (lf 14832672917) (lf 7084369478396991160372) (lf 14832672917) (lf 14832672917)) (node (lf 16577880243) (lf 936856485035114564) (lf 16577880243) (lf 16577880243))) (node (node (lf 1261056277933637640) (lf 109964249595934) (lf 1153022670817132582) (lf 1261056277933637640)) (node (lf 1400987) (lf 7379508363183486566428) (lf 1400987) (lf 1400987)) (node (lf 1663131) (lf 9371954913417183887446) (lf 1663131) (lf 1663131)) (node (lf 9445872513899808129212) (lf 140754334580840) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 3825541159) (lf 1135002771931029550) (lf 3825541159) (lf 3825541159)) (node (lf 11953940559313576148996) (lf 1144024264971190302) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1876131) (lf 1130538755796418572) (lf 1876131) (lf 1876131)) (node (lf 3440927) (lf 1153029265873731592) (lf 3440927) (lf 3440927)))) (node (node (node (lf 11208417415) (lf 3309923) (lf 1153022669206519822) (lf 11208417415)) (node (lf 3691421747) (lf 85764591550480) (lf 3691421747) (lf 3691421747)) (node (lf 8707854107422429315212) (lf 9371765739143089799212) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16980484301) (lf 1130533259848810532) (lf 16980484301) (lf 16980484301))) (node (node (lf 5435957257) (lf 123151745310736) (lf 7231871364596804927524) (lf 5435957257)) (node (lf 9076653868811560468630) (lf 963870381587218448) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 103367511405016791359471638) (lf 9298122882434240004148) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 8523800663) (lf 114359611818054) (lf 8523800663) (lf 8523800663))) (node (node (lf 8117414155484147122316) (lf 95668450738216) (lf 1153035866164822072) (lf 8117414155484147122316)) (node (lf 12953559197) (lf 95660598951966) (lf 12953559197) (lf 12953559197)) (node (lf 16980353229) (lf 882790748243132424) (lf 16980353229) (lf 16980353229)) (node (lf 141304359002337) (lf 140754334695542) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 1400875) (lf 1144013272338382900) (lf 1400875) (lf 1400875)) (node (lf 48933166964805) (lf 963864884028997672) (lf 48933166964805) (lf 48933166964805)) (node (lf 7047258149) (lf 972862741193359374) (lf 7047258149) (lf 7047258149)) (node (lf 3178801) (lf 5534662810227242549260) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1335431) (lf 3522881) (lf 9076536751577721241612) (lf 1335431)) (node (lf 846771849111306380) (lf 1008913531800387648) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 99135754527523827993837576) (lf 900819985864507432) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 7986815079) (lf 936833944576983060) (lf 7986815079) (lf 7986815079))) (node (node (lf 13624254603) (lf 3449251) (lf 9002749779680795328532) (lf 13624254603)) (node (lf 101716973740181) (lf 123151745007632) (lf 101716973740181) (lf 101716973740181)) (node (lf 1513262256791027728) (lf 6715425586424339398702) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 17114718383) (lf 1062940781927301158) (lf 17114718383) (lf 17114718383))) (node (node (lf 12147990677) (lf 900827138327379996) (lf 9076680879959936892964) (lf 12147990677)) (node (lf 106115288719541) (lf 1135024762163740688) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510288969) (lf 9371954895824997842998) (lf 6510288969) (lf 6510288969)) (node (lf 7986913385) (lf 1044949473161969744) (lf 7986913385) (lf 7986913385))) (node (node (lf 29140078370853) (lf 878300894926897196) (lf 1153051260133146692) (lf 29140078370853)) (node (lf 12953575599) (lf 810743593928343582) (lf 12953575599) (lf 12953575599)) (node (lf 1585320401457348696) (lf 698136016963354636) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3547567) (lf 7674521149379438624776) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2483200005) (lf 3375437) (lf 9076861010750892507148) (lf 2483200005)) (node (lf 96218744414351) (lf 1144024267454660680) (lf 96218744414351) (lf 96218744414351)) (node (lf 8560262142083443753096) (lf 963882476215304232) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1908841) (lf 85222218055702) (lf 1908841) (lf 1908841))) (node (node (lf 95118293049477) (lf 3539327) (lf 7231862349700968775702) (lf 95118293049477)) (node (lf 1499191) (lf 819749693805658128) (lf 1499191) (lf 1499191)) (node (lf 14430134419) (lf 7896107279136445759534) (lf 14430134419) (lf 14430134419)) (node (lf 17248886993) (lf 1062950677531951160) (lf 17248886993) (lf 17248886993))) (node (node (lf 117659959222406) (lf 107213926793246) (lf 8781623046772594769956) (lf 117659959222406)) (node (lf 1564861) (lf 6641602571436743295004) (lf 1564861) (lf 1564861)) (node (lf 1810643) (lf 8265105225299742343240) (lf 1810643) (lf 1810643)) (node (lf 2089211) (lf 1130537661385048152) (lf 2089211) (lf 2089211))) (node (node (lf 100617059360903) (lf 1144021519279570988) (lf 1153049061915164752) (lf 100617059360903)) (node (lf 1597507) (lf 918834384642424862) (lf 1597507) (lf 1597507)) (node (lf 843877) (lf 1130517865075179532) (lf 843877) (lf 843877)) (node (lf 3408153) (lf 828737102924939272) (lf 3408153) (lf 3408153)))) (node (node (node (lf 4764803079) (lf 3490139) (lf 7674584203072756809742) (lf 4764803079)) (node (lf 4362461225) (lf 1135024766928781398) (lf 4362461225) (lf 4362461225)) (node (lf 130306155323595) (lf 8264925065921484406828) (lf 130306155323595) (lf 130306155323595)) (node (lf 68726792429613) (lf 1130504672546062372) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 11745222795) (lf 100066497314832) (lf 972859988790263830) (lf 11745222795)) (node (lf 101717107859607) (lf 1144009971319816208) (lf 101717107859607) (lf 101717107859607)) (node (lf 1098999269854691476) (lf 7527136372163099492404) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 8389566579) (lf 1044942876092203076) (lf 8389566579) (lf 8389566579))) (node (node (lf 1286299) (lf 117653516083230) (lf 9076861025044543668262) (lf 1286299)) (node (lf 4362575925) (lf 7379562406379015110684) (lf 4362575925) (lf 4362575925)) (node (lf 8389402717) (lf 1130480481410842632) (lf 8389402717) (lf 8389402717)) (node (lf 14093884496544902529086) (lf 1130537662727225452) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 57728185999399) (lf 1144021519413788718) (lf 57728185999399) (lf 57728185999399)) (node (lf 112713432342661) (lf 1008923970718318622) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892515) (lf 698140415144149006) (lf 1892515) (lf 1892515)) (node (lf 3178789) (lf 140746615734280) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2751602697) (lf 3309929) (lf 1107963581578133518) (lf 2751602697)) (node (lf 16308936883) (lf 864776894657298448) (lf 16308936883) (lf 16308936883)) (node (lf 14966988943) (lf 8265006130714777223212) (lf 14966988943) (lf 14966988943)) (node (lf 139104127590573) (lf 1130537657895387172) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10134659219) (lf 138551552344080) (lf 8560036937906308562980) (lf 10134659219)) (node (lf 3825655861) (lf 900825483422728208) (lf 3825655861) (lf 3825655861)) (node (lf 122610110881943) (lf 7379562420672666271798) (lf 122610110881943) (lf 122610110881943)) (node (lf 69826975260759) (lf 138003205521478) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 10551960982613777399822) (lf 109955994943523) (lf 1153049060304551992) (lf 10551960982613777399822)) (node (lf 16980091061) (lf 109955994943518) (lf 16980091061) (lf 16980091061)) (node (lf 6510338135) (lf 936833943771676680) (lf 6510338135) (lf 6510338135)) (node (lf 141304358772929) (lf 7674476113383164837896) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 11745452171) (lf 918834384642424867) (lf 11745452171) (lf 11745452171)) (node (lf 57729796874311) (lf 819750793317302312) (lf 57729796874311) (lf 57729796874311)) (node (lf 7852564549) (lf 1071941932995690510) (lf 7852564549) (lf 7852564549)) (node (lf 3195187) (lf 7969633027961332547596) (lf 3195187) (lf 3195187)))))))
set_option maxRecDepth 524288 in
private def p37959 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4d1c0435353806e00cc84d934b89a644529a0d12f02a6442c9a090fb0c6a4d0a9a0d12f269a4d040a9910b05c6053c9a55351846206e29a7c3c3032618bc0dd83ef057e139c38c534da24618bc0c9912f00be44e499f883310c61fbc0dd82bf0592053c861934ba47a426a9a4c833265606e29a3c7ab268b204c41a92c0a68749ac9a0c14921854cfe1e1862b09d20fba99ec4b70a1d4cee2dc852ca67344e438f84d1226d4cde269909aa66b1404993d3270a591f9e3f39136a66704bc1f75331a44e20ba987c8a5261d4cbe0a390c2a65b1c5c38c863708b94cae43187eea6534b7441153278b7244ea27dc4ff09f61562003c3ed253221e2002c07721f6448c317807320be00040028007046206e43f88813106a0fbc27384e902764c961719138a64708cc0dc5321878217fc1eb531f8f564c76409883507d94c6e0a9912ea6331d9c89d531787860faa286c0eb20be4b2c124823f25ce11bc2318221090a0dd42c6818a8a17142c2a3850ca62b12dc28453138da2184c2f653118782229401b930f904a0f5a986c04d261705bc9655309806a00c480a53078c5613bc1f7530590c61ea2981c6070c914c060308097001d4bfe3f692fd912e1eda97dc015002204da97cc01102710af6219809085730af41a082b8a5ef057439d858107361d848ee817ca5eb164428252f38b2a1a743b5522f874e48ba09fc0450112006c065413b827e007409d52f1832a013c0d552ef8886121a976c0ff02414bae256856b08f11fd644a87f48147123424280a301c54ba641692c0899313242ac52e78136031a972c6d10ddd4b8e36886130ddd4b861d182f0a5bf03fc09c48819026220296ec8a3105a0fb20d0c1910076083c0d052db8da24b4296cc11f056d4b5e04d80e2a5ab026c065471b8e7e1cf43c447178e2e176c38d52d38c76073291bc39f246d203644f880ca5a318dc3b38714898313042ba811709bd4b3e38a871305de141a966c2e30a0d4b2e04d80c8a593058c0af80c8a58f12e436d41fb833207ec01652a980be4aa2962c2c503754b0e00f85eca58318bc1f6c3c307d94afe1e1806b07dd4af613d835aa577065c31c85eca573207c3d152a588024a9295bc58d090d4ad631c807103911f8604387e1256722943d252b190fa1fee44b87faa55f190c0dc92ad903e21e23fbc8a30fed4a9694e92a5010d4aae94c8844a5530f0c1f692a7810e20b4952c8a30f454a8e38f8f2ea54310641ff8d7ca53f07e41264e2f9d920a34717529d8786064c3f4882d03761bf41f748a986160c6c67f479991521e6494dc8670b3d227645687330f371e6c44e47478abe1d1a1eac3c107a94a66451882ca52f0b1460f5295832206823a4c7390e914a4e037808a8e8f1ce43a352918e720dac3a4528f878217d420583d4a51b07e405080e281a31bac3aa40cd819a004c068528b8ae20f6c23952898e7e164c387876ea50f05741c9812902f94a1637486e30bd94a0e39d86f70eb94a061b786610e991d5e436886f103914ce39f83a10b1e1dfc3b7863706f215b43ab864d24e911762c7928088b31164299845ca5031cfc3bf927f87421dc293ec58702ba04ac0bd927b89ea49e690f87d6a4ef15dc3ab52758e7a1d543ab86d10c1a17b2049c1950092185415681b08123024c0088090a4e701bc0484791801e1e443c752718b421d8c937c8b510c91f0644f87c0a4db0e9c3b9526b832e0b7c0e552698bee0682933c3a50ed9499617787e6a4c7028411f80e2a4c306342b78184a4bf0a0c1ad525d84f60bca92dc0e3004604e2910c15f24411dce39f8772a4b30f240ca80570059495e25b8558a4ab15c42ac525383f2087a445c8a3111537fe7008dff0ab14946925887aa49f185c02b83e89053218c414524d826e008c071524b914a1f823f3c6d10e311e5e3cb87e6814b058c0525249a42e0f5a910c559068e05da3e9d2210fa5491e2b58443094611ca91dd23b0fa5491634382528f431f4c3d088650b41490e31d81caa4631aac9185241832e073291fc105026d48f607f8136a463110c918523b916e219291cc11d022e00b291bc1f904a548d62b884dca467488c2d052318942122a917c73f0b2a1aac3b8522d8ad612b4239522b904e1ec644b87b0910f225c44352298e7a1d5a913c8a51049212e45b884aa44b1f2443347f391561fca911d1e310cd488645b88a690a721bc429521f8f36213a90ec82910c61f9290dc37524014866402889f0f951db639f876ca42f2094452887aa42b1b841b5874aa427201444f88aca42307e4127520f8b9e1c52906c79d1161482e05386592401482631b8714a40f22d445351fd86d247f2902c2f706a2095a901c19903360d6a900c1f9044947fe39e83830d061d628f4c73923d147f639c85670dc21d2a8fdd1eb075947e640b87c991561f228fbc37b043d200e4558802a3eb0f2c1e6855891d323ac474802ca3e7043436e84dea3e309ec8f7c1f906f60d6a8f6c15b0ace05aa8f5d1e3102d47a62b3874a90e71f7c40fc8a30fd11e7e3cf881e8f1b1e3443985cca3cf03fc01651e5896e137a8f1c8ab1151478640a91df916e1f4a8eec8bd0fb721bc3ed48b5916e22d28edc37b04411f3e45a88b710291e763ce87cea3b3056c2b0836302d516960ae8583071a05f22d1c5a50a5e168a8ebc65706ae15628eac4470909) (ReplayFast.packedGroup 6 0x1eca447c897111d203e89882bd101d4d4e10685fb08a64e12407c00507e63eac1fd9115226218249bd863521f618c489a84d3213607640a090c326a6005430d805f032608cc0dc87f1102620d4407537b9f564db6898800507e60fec9b99114a6a70f247358e6907d215c4261844326814d463fb826ea68313ec9bd8558a66f1fc4409883507e14cce89783f7222a10143f48faaa65f064c9c948258d161fc44098892812b025406c480f878604e427383f08fd3012c04547a987e619223c7c8b7101e0cf223cc14d266d07362b88478800b073489891230f1e001403890fb00da417c118805900de430c31781930786004400d82bd225e13ac1f7882f1066229443188250fde06f415f82c9064a44e4319850d222a051484d82af226e4c842ff803d07a24054225938287d70afc193829f877644ea002d131039a448c14f90fb0c5e3eac3c783eb00e6417c02c81d901d613f43f488a30f46021c9a98005225d13f60c981d926a10fae14f90fb00b2430c8918fab0f5201fc9b39139029244bc9a98141213618bc3c783c301e2405427e84d3222a0fac411937d11464d5441693328f533eac8618149225e4d4c14f912321f601640ec80870c5e0f0c3d587a91026218c41a87ef07de04bc9aa531b8b1a16f2154c6d10e250a7e7d5807721864db403b90c30f1e18d48918059003e4d4c0a0909b053e0f0c170913925d24c1a14fc3c31cd639a41928327038e0a7c154839f06b6090489a935b25d34d04417478fa5d2442c03790c3057a1e3a974d10b22463eac98d910b00b24cbc03b90fb26a60f0c0a6909b25d2228c41183eaa683229441283eba6820faa9c4c5bf07d94cfe1619354a64b011c0455301a5fe0362272c4d5226d1386270853f09c944ce04b933e8f2b01ac9c4478f829644ba0e6d123078607347d59131274a1e54861934721f601ac3178091086610ac897911501120054017878f07de20bc452882522660f5a3cac091086644bc0a293a28f1f139c27493250279035e317806b03260f0c04b823126021e543c9878f1026218c45288350fde1ed41f781bd0262035a9d2d10b012210cc89781512747426c9d0c04701114cfe9ce933ea73f0fb49cec0d927374bf441853998a9e152428253978bda080434a8252a6df2094452806b26dd4e560228088a72706e413887f78fee1fa298ec62f00d64c729c8c04501154e3631a850d88564dca0e6d1310a1a07329b1c3c900a24d8a286c50d22454dae87d931d26a94d0626984d526d64452286c0f1202a14348978153029e0524885909b218601340b792ed247a0c7c0c2450d81e24054075905f00fe14347358e69271a442c27e9139268243ec0cb863524d607240e590c3048a08fc16a814106b6426c9c7c3b505520ca227ece6b1cd213f488a85ff226e135484d814121861404171813aa71b051c0a690c3213605bc07f81390a4a061a9c5c2e3064d4e2699f92c5a6564b129c3c44309154b160c992c4a70b192c331538382de03229b4c4e70e2d143603f850ca68b05bc0c2450da24614349a290faa6cf0f0c164930726aa4cae9958832a68b4d1489c9341832618ac02f80eb20be4e0c41988630fde4d540dc82bf059208a492690c28a1b4d1489c805f01d603c482f9015270620bc4528825268200bc01b8033222a426c0b7850d25ad4d0631a83c3268218d49b3910b24d64da486153838c560fb29a2d34522454d8e23783e8a68b4d8c9a290faa6c718cc0cb93632636051c86182ef0a0204ea9c0c46d08c615629a2c0eb01e2417c9a29014a6ff16442ac5367829a4d9a9a2c62f00ba064c96b822903724d143f8537d87864c3c3f544fd87921824213805107d211b423184c30ab213f49bdc5a70a594de61e083d6a65f4cbc88553718c4e1a2a9adc62707d94c2e02680eb2616417a2e2c16f009a03220e6d131039a17149ad9370a63b4c743f8535b8b8a17bc31a864903de442c93590c326f24454899c5fb26b644ca9bcc42726d94dae2ff9136a6b3017c1f646d380be4cfa176c6d306b50b9e17382ed06b517169ad85c4a69b16fc95445c5a26617ec88a85f9226e448c2e286350c6643ec268934c8b8b017c89985fb222a17e489b84d1225e4d3c3d58813106a4cfc89c86d10b894d3e04381530292053c01793092216430c84d816f055e4bb22e2c5c50b7e1eac3d4881310c620d43f783ef269e139c275935921f50736898936b03994dde45288750b994dd60cb81caa68344bc0a99340a6e71824324536ba24607bc885936b26e3076487d536f905e4b029b5c05f0786065c31a926b0396430c1709139260e20bc452882526d64db60a4912ea6d70f0c9a9936982824d9e1f5909aa6cb064c02e92c58c5a4b129b1d10b26c30b840e5535f89ce0afc09e41cda2624d6c0e6535d8c5e4aa29adc6b922754d6638c82ef21854d5e1e09343806e0f5a9a0d34322154ace9598824839b44cc8989123268207348985355832618bc0dd53478c6a49aa98cd319226907369a981cd227218ac95443eb89a60f5c88a41cda68e43ec02f9353010e1eac4098893106a4d5486181cd05c2051c88541cd8c6a065c1e181cd045244ec9ab8627226a1d9c38b84e707d54d5e1e183ef09ce1c5c3ad8767226a192c34453558c6a065c1778501039a1c5c114875b22761d9c89a864b0c4e1a229a3c05f26a6)) (q (ReplayFast.packedGroup 6 0x1949ad51ff80de4e528f4c06b26a91b4e20286d2a277065c95a51398e824b1a0d0c5fd034144de39f92f2a25f01ac96051238e7a49da88ac73f24fd442e03a92628217058408546db8e821b6a101c19904051dae39f876a8edf1cfc3b747718e7e1dc20e4c1970391071e0cb81c682ef057c0bb41b3832a06ca0d8c195036106b60ca81ac835f06540d741c5832e071232bc7430cad1d5639e87548ea71cf43a9428783360a1a0d5c19503551d6639e8758a1f70dc48f443e987920fa2861c077248521d62ca8874a13701dc9a34e6b874a4a22734c3c9249d20b62bb91fe844f019403590568397119c1f440058206072c0378089000a20b411381030c7e012c2938434844f040c0e5806f044e0222416c10324e6072a3f8c4b70a09089e00a81388447088c1a182268fcf150424546898d421b120e5c1cb218601a489144e5881e0f5a236c09701b10fae02083d6876f05bc0908023018d0ec60ed92ae8397001489183eb03960fcc20183f9225e445426891370e3e4ba20e5c3eb2246040c002846d2216072c89787250e5644e489b913b26c20b8c368868921f5072e9628005224618842729139039643ec0ed929d114621e432141cb87d611b48858103000a1c7c89b913b00de39ac734819705be0c9c19281c503960ec41db82a10c724c9a272d2c508da442c1f580052246188408193610a020b8c87d871703b64abc98c446d87d600148918621063a0c2c9b580050e621f9c89743eba1860fac84d8145225e050c885913b0b724d221f5d123000a0fac20183f9269644ba1f5d0c3000a0fac87d84e5224600140ed8621078620b440987f126aa04bc1f7883310c621fc96843eb87d611b488543eb800a1cc41f5446d82064d84236536d809610d2272c5f30bea13929b1c60f26c547c61d191f0a02b01c40cb92b50c7209041239014a58b4b14002536180e2213a968c0050c424b429a7c8130fe14b460ed8642a26b07c432147e78e4e44e431d850105de1f9a80ac1cb11270b541ad4689800a4b4489a81930c420f0c0ed8233255e06e42e087f1102620d444983ef0d12139c80a5349877606329a1c44308e94ce6036808aa4e318dc93852af832608cc95752ada55a190a99ac04b08524a4a999c3bb064d4c9e1ad823f0911490e0cb82ef24854c8e0038642a63f153c287530f832e0b8431d81c6a0bf110c242484f832e417a1ebc3c10bea0f5a272c84f2229135e1e184e48993135c264530b90f60f042fa930ea6130f042fa93428377064c0dd52c58be64b1211ec19326b608f49a452d38c424c7a962d1370bea134488a52718ece1c4a936c0e5010d40563ad87169f5701dc0cb82ef25a51f9e002872d0fcd20b641a800509ff18841f641039f56040c27f84e7105a448a42dc5c10c8520b6002841b03e60f0c310805f07de20b445181530292053c3d1910b2186426c07f872b226e0abc9a780f1202a01340b78120909f136489b47fd81be00b227fc0051f56040c288863f087a00140f9841b0a3630da272c4eb07dd133e0c9932288f313c429d884f113e216a236d139000a1c7c89b913b055e0eec19443eba25e001439684e4848b17d430e86428207040c897417381e2021a081cfab2246017c00284070c420f0c0f9810321f605cc885824509ce0fbc41988630fde0fac9aa424582e6442c002863f08da430c9938439048a4ce214fc621000d091614f938a82e7040c87d8fab2246017c00284070c420f0c0f98147218605cc28084e722724b141f741739f56001431f8479264d040e8918fab00be00142038621078607cc31f8197048a442c27f84e707de20cc416886311461ff43d1926d218601dc16f84cf02e60c9c0e2843921360ea4114810304e149b68918fab00be13fc0a0926d2135417e31d936089ff0914885846d09f6430a236cfab000a18fc0a0909b08da4c9a122c19722463eac27f8147029a430c84d80770a4e091227fd123000a3eac20381f30c7e13fc23cc479087113fe0cb80050c7e39ac73489830e5a1c9c89b913922761b4431d87130ed21d9c362860d0bda1314266864f0ab113ee16f813a899f017c00284070c420f0c16f8077032e04ec27383ef105a228c3d181732136091607f84ff00be39ac73484cf09f647d4938802f2612027c016417380be001420382df00ee07cc7358e690066021c07580f120be4054926923f24c609141ad8173076a0612974d335227149261e08037249111b62698438820701541e481971cd639a407580f120be405403a809b261600b4236846302064dfa936d2e9000a448c31083c3080e49b2974c037269549c600286210786101c993926d89ce4ba41f748818f562204321513191021eaa43ac6ab24d9203e34585cd111a229443a47b78b0249c2002c80f00b2448c1e191310f6e3eac037807100da430c87d905f032618bc00286310c6644d489c823d09de0b249994005800a44c43db8fab2246143488a83f7057a44ba9a0c165266f0ea40c247b7901e01640088021224600141f991311cd639a420283fb225e445430484d307d2426c2b884c3266e186c31a863121f644d40c981d9046605040dc90c30fda01cc44b905f0f6e03ac06c8097202a118c9a05337a6da448a442c8a511094cce99b81bc891b110c2ac448989121524246480fa24600141f9880f26654dee06c87b39146) (q (ReplayFast.packedGroup 6 0x2dc038809107e6001485d8511278e06f49ca901301d203ea85dc0b700e202449b68088a12f05bc0c3506b91721d8a236d0bf202201842365067840217b2832c5470a9e122a82ec3a90319037622184492705036e06e800901b5415e95583eca01b4a649e048b78a9a155c2434791846e1a2a2e5c655013b02741014227840207e434241bda24e10cc89240fba512113c9f040b781220fcc05b905720ba18bc07d9061086610a4831905b03b64ef495a40fb816e001407d80f51ff247fc823905701224174317822707e613ac1f78835269e126c82c85cb04c206f415f8327077641aa2e5c1bb02522e0a24dc1d710c103ee05b9057000a024482e83f301f6418c215905b225e20c4424906b093a113435c906481f70fcc0ed862f225e4abc94c82bf10f241ac833933320b102de04883f3000a425c03288b701de03ec87e8433085243fc87b86210bea0fb44178831244e1ebc42480b7093a01149ca844b00364e0c3c840fb800a22dc077909700ca02441f980fb217613ac98b882f10621ebc42485cb085602dc9ca801b008a126a05bd0f701de40349748097007a02da2e5c8b721fe4414392872b22064f1488040fb8a220fcc03791ff01f610ac87f93df0e4a440c88283bb271503ee806806521ee4ba401e80fb07a6172c99448b7a12e019404883f3000a44bc41a934f0c5e08c40de82bf01de20c497e88b701ba04a485e83270776432287cc3bb218b165c0c65097a12e43e2860c49d26324a2284cc5fb012e00f410680b924560f5284bc0050122425c2159113086644941f990c5202601148ff93952182006c00e93db028a42640b79383024215c4157927f09b5431611880ef00c6425284bc23101de018c1f9912725e64df4960932f103e0ea443c8643256a17cc9e3912b22121c941948327225a0abc1719099028a431284ac097089e03643d98845093922de45b81bc8937148424d814508964e0c84a4791a772425207ed22700ca0f0c84b901101fa025c9ea8790a7bf43fc9ef90fca213449c3989108a7c7113494753e1a63212729efc73121e94f762218470a7b743040a59108a7b3037409481bc816f02dc24d816527af165c0c353d5a51200e484b53d380de02229e8c8ab26354f3e3e491d8a79b0abc26d40fb8782025c22780fb10460f4a07dc00f01f604e29e5c15120854f262b484dca78f44942149112a78b4ecc24453c3800e4ad29e0c879256944b6031927322594efe2fa864310f2207c9605121a76644829dec87927774a6489753b980824de2833c643256a17cc398905b20ce134483053b7a18242fc8048065012e113c3dac7b501b14aae955849ca76b04640855289807a4a229d9c6d124e14ec69d78bd10252341a9d7c12f02562ef29d6d21707a14eae0dd932b07dd4d9e24e864308964d9a9d4c5f507614e9e586812b15314e9611881b890b706e43f6881f111e21e442d868aa3af18bc11891d6a747012c9c9c60907d14e263508488a6fb188c3179126a4d308c4934536b8c661922931c041264142f603290bd24c642ea9b3c5ef07d1431685d8063218243140ed9272a6b70b0c957409f813e03229aac07101190aa631982a8a697065c31c9375005a0a04085524da49a44340ed90f4a6634cc41f7534789ba153c239533f888611ca993d009218a430485f862100ca00f49949288a63321244135313a01213ac80b53078c1e4d0a980ce651cce1562902c3a324091ed63da92fd244e20c497fd38907a94bce89381db21f14ba6806844f21ed4b4690b92b4a59f441c227900ea58f4ad42fa804110f64b169139378a583018c118862303714ad62fa8642893f18841f692ab093d4abe89792a5a65647a294ec231012e18bc9345289889e4a3a941c06524e5496e92d912ea503183c1f4527f8a8e153c2435277889200b2939d12f0c5e08c492d526981b24bfc0dc5263a25e18bc11881d724b720d4927d34f037149360f881d721fd485631c81c8915714f445551d7a60206f289ac58d25dd22de15f813a91571504243462d8c5a4a9206bc0e701ad229631d92ce876f01341db43b18c460ec2451c5f1226908f6313823c913f109c3f4489780e6493244ac07324b521de3a191d683970f240e544fd80ba13f2437c3c9262521b6035936690c70f0c983486180d64cfa42fc19124d1217639c928081a31cf406845338a66117242cc585250505ae0ad816a82f305740bc417f82ba05fa3a7c7390e9d06960c881a4834706440d1416d82b605b20b3c15b02cd05a60ad816887a30f041e843d387820f4a1ecc3c107b106060ae818082fb05740be417b82ba05ea0dec19303790fbe1e183ee8373064c0dc475f8e761d7a3b2c73b0ec91d8639d87608ebb1cec3ae48218e7248523a5c7390e950fc61e183f08e9b1ce43a647638e761d8a1f5c40f07d51f7641087dc8fa320843e847c590421f123ffc86f0ffd204e437886c8f8721bc3e147ab90261eaa3c9c8630f2520ce431883290872254421483d912a20f23dcc8950f7120ee44f883a900b227c402478b91561e2a19ec8ab067921064558840902322dc4084809916e2022424c897109109e645282788f5f22943d7400f9146003a2e6c8770b9914ee430853a90af217429d481190ae14ea3ffc85f0a751e2e42c853a867b204419e42798ffe09e2007c78b001d1e4e3c9800ea487) (ReplayFast.packedGroup 6 0x25c8a591cd23ae182c15f8649064e18c41dd86c6a4e740fc07a927321e2467401e844f01220fcc8da8069111d49ce81f8061266a467404883f3085e10cc8e091cd01f703d407d52658922113c0e68bf4a0b7018415e8061239a1cb48e884d1233a46d41fc927322be01c48e6806124ca4704217872d23a213448ce81f120b64c9496390b6a0c341841ea5273a39a018493291c10e5a4744268919d228a07c48da83f900d60ec48e7848124e6422a932c0610e5a4744268919d03e2416c20592b510f246d490a922ba776457a90ac40b01ba40fc893c04521ed416e82d91cd0c4246d282dc61b00c210cc89391c120b6078c324860b2295449e35f91d2a0b7449c82d915ea24f0184219861b05f23d9c7b18071271a449c8ce93252606452c85b82b9051a30441fa91b4807700ec1049294a29f010414681a2a28f10cc024929280cf019c16181baa28b01842fa91418be6467426891d0a27f18540d8513389a60ae2896c27b07460bd2895c37b2401449e0248071208d449630581aea24317fc0208ff8a22712dc9bf51098ae24d0a85fc82b0f2e068a030d1cb00c246d485f911322964424017804b008a467481f83f70412405288fc06b0c5e133a88ed1e926be0fba88dc4d923a144669de8642a22f010c2fb937920c3489c8305113809244269e98060a17f42fc8a5804927a542fe0f381cf03c647348af90bba136460284ec1e7081e4052030c0612369035e10c81aa80c3427406b903f008a472c2858061012102568e0919d0c12072a030d0f109d6422c03083f3012a473431083ef106a4d3c85d915f03b64e9285dc3f321e213ac8458061012a473431083ef105e489c03890bb238210948ce83eb274242da85dc09509221b14350913a812b0fcc87884eb2116018421891c101de4c5c418883509124bf49a786312176457c038848903924e841148094a1770184118862f27b1427606b903f212b011480fc06d011113962fb864281af43c48e580d721161394036901ea037012411150158c064a5490e937889cb46d48e590f101ae422c03684e509d6142c559901b202a473280dc0a7085610c48ce91c1039a113c58a501583e2079c8c09015229513961f980f52382406c21891b5233a473403484eb007a188499884e4a0d3217c831d24b20c321ec321505b8c5e46d2823c6350c164dd40e481b123e206ba06bd04707e6039c87891cb236a142c275814b153a46040a28125216e416c06b915f00e24e8282dc047007600f48a5919d0556416630b81b0a08f039c8e5850b21e2148c9d3504384b62b6280fc08b008e051485b501d885e024280dc04b084a023280cc617035d405604990118e564742804c4d323393fe69b793789bc7012404448f380864de23dac623277d171e31181e103711706317806b09f708cc92d44d7a67e110c29e848488db18841ff83ed10624a64424887926cd0f5e1248639248103f6124921481bb4b4494440b781fa037405b8071000a022402280f51ff1085e03484d6837b18ec93240fd81ba02dc0de904701fa418410b84891bc6378480a8145271e410a10bc0dd037a411c07e90610296416207ec0dd012210a482d843320c6001405b83f301f906f606e80b700e2024400281bd20c2085c84d905927424f2a10bc0dd016e001404881bd20c2430c834872520c506f61f984330852418c82d80fd80e24e5407d8ff881bb001407780b701ba01c49ca8635039208a4048842b08660fcc00281bd00ca085c24480fd07ae405c04b844f007a1ed21ebc0710c6a0724114939501fa01941eb9313201236a46d59317105e20c491392fd01b205140019003264240740a5900f055e40541da832887af019404b803d01b24edc97e84eb10624c5a07ec06501fa11b49cd9316842f06f40328005016e037403893950c6a07241148091085610cc1f9909b2186085c80b9141012e18ac9cf4217842e4b7c1eb900f02a2400a1ebc0652129085e03290112266447a0dec0b701ba0244215911300e24e548098005089e0fcc24490990d5a44a204ac065262e23cc418927f25fa02549a540fda22e13ac85f40dd816e01c404883f3000a06f403280dd26c24e5407e9147203218ac074809707da20c497e80d9045244ec24440fd816e01c49ca81bd00ca001404883f30c420fb4417922701fa03a4044802f00960f5c80840fd800a06f4032809107e618841f6883125fa20bc91380dd016e01c49ca84fb042e10a499380fd0b8244ec114846d01b2000c9bc45c180ca18841f6882f244e1704808901b26f2000c88045c180ca18841f6882f244e025c9449101223503f603893950b8e17cc2fa911d09aa03f210bc06507e618841f6883125fa01c49ca93610b82025c88080d9042e08a489d45c1a02e1c9480f4217a29e1c9489f40dd837a019400280b700e202441f990bb0852170488c80ef2206406402280dd089a42748a2409d842e194404e509d89121abc8a440dd800a0fcc03291032032223c02080dd2139441e1ce83bca20700f4227888ea12f167c3c58866911f12744238845244e4a6497f40dda12e03742d384868b83019431083ed10624a64424888f10f2170407791070939170695a86432206446c2e08790a20f07c49ca92cea2074ad432191070be61c9c88e9121223d44060329243046e4e7287bc071011142f631d81c8837b)))) (q (q (ReplayFast.packedGroup 6 0x472c8da862f080a4aa40e9921522954bfe019841126f14a7602781aea17742dc94e91cd012a457c0308ff303c200cc845805b01d64b043f793052176021a94ec0611fe600cc04a915f2116016c005929d2296074c8da862f01d64e943f79305010e100496ec6b523814a76305800b0c6201847f98033012a457c845805b03b203ac8da862f09fa19243f783f3260a021a944c05304e149ae03b926aa17f014c30a82b10361133e07584ce8ba317dc01d4247810e4b143d24095a116002c04a80d7a39a1acc8e94095801618e406b80950d42072204ac0611fe601dc04a40d780c23fcc0f980eb001618e402d8f671ec646042e881c726ea091c12091b5003a00448e7914b01ae0d6c14e82870ba606c22e8d18100c23fcc0f980eb00161a842e840d780c23fcc02d91cf2296035c85f903ea39f188420391ce8ba30b5416d800b0c7201847f9805b0392006c00891b5080e18842e8914b239f00d4804c5f7229d17467b38f630ba242fc81f80d7201142fe31080611fe6101c01892a88ba306ac0d782a70ba2080c1ad41738caa080a04ac14721e1002e8e791450016473404a903f217e05cc8a590638bee1874831803aa4db00c402d926ca28305348c04173a512472c8a08172a51305cc982887f217e473c00591cd0c3a451495a8643233a17bc2f9873100ae47448c082ad036105ce0308ff302e6017c8da4173a17e01847f98095207e00c48a28172a2834c1443f90bf239e002c8e6861d228a190c95a9140a29f220404350bf8016473403090bb1fe5025600591cd00c23fcc04a90bb880e46d282bc04d02de4bb41449011a17e4de204ac09523694026109835a9ecb05bc07f85c38556048204ac0611fe6017c8e7800b239a18748a2809500a24f0c8ce409580c23fcc8e7800b239a18748a280952116170c07592a890af1cb48e845c38912002c8e680611fe600d401b80332296467485b86170396108426c90112395025604d80611fe6017c8e7800b239a187404a80370066467485b93830896119c8e080f720ad025604d80611fe63d9c7b18095233a215c8e084670b864e0c8e5814f216d215e0308ff3239e002c8e6861d228a03dc95445c38996130c23e847f0ab113ee30e9322812b002c8e685f500c23fcc02f91cf0c3a4514991400b80c23fcc2e180f7238203c481f87ad233a00dc8da8095228a002c027914b0c064de4027914b012a208c41593bb0f2e215c8af400b80c23fcc2e180f7238203c481f800b236a02548e7862700be45147b284fb22bd3d960308ff30f5a46748da809500be3d9c7b18075208e452c42b8f61a5ba1f7a42bc60300c23fcc01b81a3252a0a2410283b7216e05048a790bb21e11eb630484230395170e0308ff3236a170c04a840507f610048e5919d2382134c2db8187031a132c346c37702ed170e8e791b5228a170c2e0915e8b87170c8ce91cf236a189c0308ff3001645147b38f6300ea1a348a5868f806a4aa2346c057208d072e02881ca8b87473c8da862700c23fcc8a284cf806e4aa2160c84310ad0a2e0308ff3082e103480491ca84f318a4267409982de4b9a005d1cf00c23fcc845805b046e03ac00592990f66036404b903f013246d2005c00b230209e40308ff301d6016c8a291cf0f461eb4043828b207e025c16090b7028246d48788627213649a48af42c1851640fc1f980611fe60b0498b43ab87f646d2160c2790c12015413883e92296112c10480b8851702548da427980c23fcc01780350066452c85b82718c16036e15581b0801701847f9800b006e00cc8ce90b709a64a2204cc0952485003614792fe8017473c7b28f61228a08dc0308ff301d64a7402d93190f4a1e8c44587a70ff61ecc06d80d9001a002c04c924b04de09c43468361075616243b088b9117a1fcc19e87db04220a2c0be81a30582170c13c468d8d1a1724347529d80c23fcc07591cf046e016c8a28031012e4a7498cc0611fe6021c0a9814d239642dc2699317a36a0fec8ce53138c060f5297fc60103454bf61fd83eca5e703cc22781cd15614ba6313803101e64aa2222c4450cad4b4613d82f49ff317fc7fc52cfa7761e8a04ac0611fe602541fd80512339475e04392b9037145168eb9144a55f182c32451d7a3ae47340308ff303b207bc0f2915f2302452c84d805320b643c2955d22707a54a769bd87a2a513054c8e55273828243c290ac0611fe63d9c7b1860b036248ac878921500ee411a915c0611fe6051c0a09181055642da8ebc06103e63fca8a2c0611fe645140f2914a812b01847f983f308020fec04a514580c23fcc8eb9181228a48560ec915ea3af01840f78ff2a28b01847f981f3239a182c84d81b121e20aac82dc141216d035e15380d680c30184048905b228a10cc8e681db224e457a8a2d1b520b6011403091450c4218bc8e6915f08664d528a2c061228a0af48e6514580c2451490a807100da457c84592c1103e21e493291d6a42b416c022808b228a01841f9842f085247048ce9265242a48ac43c526587fe190a82dc06120b6475e80e91c0a0b740fc030905b23ae499404783f3085210cc8da919d239a188406e5265a0b640fc0258049233a452c111820924c9475e07a805900e201b48da915f253a422a82dd03f01ea1244030905b230249cc0258429011e0164038806d236a457c84581cf03b6) (q (ReplayFast.packedGroup 6 0x3c8c40f93a5090237f2a0bc55702c215140b18197005a0f242ea8477282e3724a0e81af1ce9508631092a8a83b057ca0dc2092835505e2a28557079211dca0b820b0bfa26c4a0e8db51b72010ca108dc50c420fe4a11c1e720d150862a28557079211dc10589b1283a36d4226941f8d6a36f2a0ec3c908a6114476b83c90d6e3bcaa0bc5d502be505c106941b936250664889415815e2352a05c34506ae08946e4863f1b9a1b14a059414a82f06bc6d454159b9a37242f8834506ae08940b0834d02c636b412782331332082c6d492591b6a36e403583f9076126660b0816313362664016540b82c2058c0cb802d079236d4a08940b2827082c6d45411832e05840b1941303e635740249410a827058c0b0861d032e5034a08c02d281f17540d7540d82c6058492c8db50092014c6ae8da308264b1aa05cdb907f212a44d55409825605ea068c57306fe03420d6c2ad035919ce059816c8ccf199c33985eca80f183c30684daa80b15848af5403896e149c26e425585620952a00c1ff04a54ffe1e483cb08e14ff633886650bd94fee2c08ff324de167a9fcc67708ed4fde2b093e49fe70e547f953f58ac24f949f9d2250b414fc63228434a7df03040bb53ed8a9e152428453eb82fe4fa691d859ea7cf22d48ef839b275605fc34380d3091d4c7e2c8931f091d4bde25b85910a4e4bd428386f102464bda9c3c4a5270d4f961b680ad02d94f868c78fe307f646929efc3f5081a3efa9b3c3850ea9472e2bd936684ab18540d9425184aa0d2c128485d8aba472c42e53db8cee11c29ecc77b278f1a7c9e353d58de21dba9e5c79f0a754f1e1d38770a71b15b49c653c58d0e06d41cf824ea78318ec0e353bf8abe20829dec4bf02154ee61bc9228a76f01d40e253ab873616243b1539f8b2644529cec367033e0c5414d40a5889202929cdc611035d4e3e08691e6a71b1e14914538b855e1bba9c1c1bf0649035e36b80d6a1171bdc44ec89d21f51d96399908b0ec106063b291dd030149160699244a6ff165488a537d8c2206b29bdc33d10160b2a7f9c5811fe54dbe33085630e9d4d9e1c29228a6bf158c42e535b8cb21d62970c1bf25c14d2e33a86690bd94b762c292dca6670e3c3b0532f90a613d28e6c38323994ca613d82b6a64f16247fc514b86d6452c3a553238726161c09886fd03020b3c98ec80d0fad47362b691cca63318e40e35317916a1d8a450c79f114147363c091cca5e7478c3a552dd8dee1d82939c21f0c2206c2915c3710ace19643a65215896e141a909c82116ad479e36e82b6a3a71be468351d180ea00b28e6c6792451472e45888130b352e961cc839b1749470628985a2a36b0e6c3b0919da3ba05fa8c0c6370e25457e088816aa297484c14c5145917245068f18820a23b0aec88dc351044143c61a58220a177481c3a550b78e66422e3cd88baa0b70e7c12944c5898a156281fc7030ec13fe61ca8ff38df21d823e6c45710861f32429c85311793d9e30a81ac9ecb22b43cd873690af1f243df47d980a606aa3dcc39b03021d84347c1230de20bd232ac60b03590eae3208ff085bb1ee43ec428b8c0600ea138c60b009206ba125c07323cd041e31781b8820300ec07887e081af04041434095806a03c43f085d08017002c8da40618c5e1a3a005c00b01ae041c8a585f70016025407e915f0c5e01848a2911880c3002c030824b1fe5041e00580611fe6041c125d1b5080e100496e91cc820f46d4145800b012a03f48af80611fe63d9c7b18857239a182c13890b700660eac083824b21e2195414e82ad054e47447b281af1ff24c848ce83c903f60d6c16e81369ff301847f9862f00ba4514411881f253244727b2c0611fe600cc02b8ff92339195642b91cd0c1606c402b804f207e4674005914500c23fcc35a92f32381092e0308ff304e2416a083c3ab00c23fcc13890b710ae4734305800b0c62025414581951ece3d8c00a81b1053a0ab415392730056008c08386db0bda19541ad824b01c50eae0308ff304e2450485b427190ae4734005828b012a03f48af805304e20eac07f862f00c23fcc02e9145027248f427382bf2755215e0308ff31eca46040a690b7217e215a7b2c00b012a03f48af862f00c23fcc02e91451eca48ac878908b23d206e415f8229112d422e005809501fa4c748af428b80c23fcc04a8073236a43c414591cd080e0eac9158f6586520eec8e945bf8c2e10840e543ab8016025407e915f21e245149ad91808517025403990f10022182c91581b081fb01d407e409580c23fcc04a915f21760a2c0e98f6500a6452a145c3ab00c23fcc845805b0516467401b911b010e1e8c40f809522be4e941d580611fe6422c02d828b233a00dc88d80870f4a489c2df9378a237422c03080eb1fe50eae145919d00c20eac7f9428ba17601547b2828b09a6472a7b2d0bb012a457c0308ff303a607740f0914b230209c48e6428ba42a40fc85d908b00c23fcc88d91cd0f5a4704076828b1ec9446e0308ff32116106c0758f65a236485481f90bb00aa01847f9908b00b6021c0a48153006a43c48c08f652295446e98b911b23994c5e3d19299242a40fc85d809522be1eb48e0828b225e46d288dd0bb0e56446a90ad0bb242a473426c91d1262e1cac8e5531789a642ea90ad08b00c23fcc07280312176015404a915f09a6) (ReplayFast.packedGroup 6 0x222441483d48d9b189c1e1820d0c9618d44458e5d1d5e182c2fd935308a617b444189ad0d9a1e32445c63506a6154c84d884f1116182c703c5ed0db706b436d488b8a9a154c2878e611c6e3a0422984ef191518a602b86288d171e9c1ab834d0316093c2a2854d0aae154c43b8999002e00641a9868b11160f3ca0881e703c6361c6b986350c12213c2f686db2606108c242488b8d1635741ab8999069a062c12787a71c0e192c11493711aed1a2e4cc80491bca15142ab804b08ee0d141ab8225069a062c12787a71c0e057c2a685530d1650446da81e703c63b7c757936121360af47778e3d1db614242768b47191602bc563468b86ae0d340c58999009237942a285570096011c32587a7049e08a4017854d0aa638b46d493531106222c3458627260138b62a2855303ce38b422994291b8a10c431a9303057a137a716c5fb0c96503c3314e079b1e50b402381e703c638b47a58ec32136393415e81451e791e9e0c58999005e1e9c7039411041617f494a87df1116505c6c7804b1dcd505e114864b0d16189c6bd804b1da5381e1a28357044a08a47039417285a192ca198d5d26e34d4c441888b26e235eaa19c15f009236a407a80050956061aa16cd8f009239e2a0bc5fb005e082c94a87df0fc61f9444588871052505ca198dcca82f192c34593532859381e0178e07282e357402580491b6a37946d485fb04de4a5492587f8a82f083413787f9110a492c9a981a12823504402b804b1ad550466bb80491cc1381e2ab85451b9a363c106804b08ee3b9c448c45315891e9e1ab834d0316093c1148999005e1e9c6f28e070bfa4a543ef87e311161fec137822901e23734325942d0d151e9e1ab834d0316093c1148999068a08942ab81610a8a058c92c84770f4e03c46e694110c9636e4313805f0d160fb441988908f4f014c0b1816124b208a4017941728721e9ca08820d04de1fe444293531c2e05040a68e3d1d5e50fe16f92faa82336d41fd8db88f4f058c0b09259010e1e943d392270ff609bc1068db51b4617ec97f932107aa37046e894292822371431a943d885a4c0aa1ccdcd1dce0834a1b541782c6058492c805f1b723c24106826f0ff222149a98ed29c0f37946d48e7901e209bc3fc888526a637fe730862980aa38340b0814d0282397471b82df026d062e31494170316381c6ff8d6b01e20d141ab82251bca2a929f5c58327d55096078802f0aae15342a28553284a021c02f9300a84b053470680551cc20fec7324e079ad6509c0f981c90c6a39c20c5d4170c52062ca1381e503ce072431a8d86831737fca0b834506ae08944cc8629284a37940b181a10fc61feca1d818b01c635820c5cdff068a0d5c11289990c5250946f281a10fc61feca1d80f104e6155c2a6848502c6038c1d4815f031616ec7034dffa82e0d141ab8225133218a4a128de51b5235740f28dfea85b189c6dc4dff868a0d5c11281631bfe2faaa0bc34506ae08944cc8629284a3794a168da9282e079c0e78dc5281a36b2a0bc5fd005e057c94a87e30ff6505c6cf8237266e09b2a16c5450aae26640258477068a0d5c1128629284a37940b1942d287206843f188870ff64d4ca1d80e31bd550ee11b80e704dd50e602581631cc2114c62d823701c63782a16c04b28723984229942ca873012c0f381cf285a114c76f940d1d1550b6a168c5aa84b37942ab85451b9a39e4a1c8d8f009611dc773845317ea079c0e79424a873373407881e5154950de2298bf4a86b1144562543388a60f62314c999068a0d5c112855702c215140b19259009211dc3148ee71b9a363c229820d17ea07640f994259d463d2ca06c635039118a62a2855702c6058492c8477133201241a28357044a192ca128d5d0c5236b40e4861b0c6a37140f9940c8c5307643145425841a50942298c5b17ea50b61308ac4a84b08346bb80f128323a2c0e486351dbe07cc5525419846607645f5540f911220a41ec4629846618a402e8825904a06e24ccc34506ae0894a168998a817017c4d8c08722624ad24ccd40f068a0d5c1128161069a058c4cc8de5136250941278197005a0f24a1994292832502c6e286bf1bb150660af9418a86737940af8911282a3722a12d4172827155c2a6848e9bff08dc0718d9e9bcb37fca098dc89333503c1a28357044a155c0b0834d0a8a058c23b83c9005a065c12794171bca26646ff94351b9137fe104820d1ce937966f2823704623a8a6f2c5570a9a15142a98de5046637faa0bc16301c5503e1a28357044a50b41a6834506ae0894a0b9433049a503c2ab81610a8a058ca1a820d284a266401683c908ee26c42298e8b046237aaa1acdad1b3e36a4118820b133150961a28357044a503ca1a84a502be08344879425136150d6a1988b6a85b05840b1942ca867058ca18c6a101c550be95c8086a85b06bc0ca85d5005950ae1c683ac936305840b189af136200b2a14d42908a211346da54299b7a114c76b5427a84e073c0f28d6ea84f39640ec8d6aa83b50740f381db1cb1507673881cf1d35503e1a28357044a05840b1940f005a37240ca8e750412057c487941d135e509605788d0a83b37240ca8e750412155c2a28475090223440738dfca81f0d141ab8225282e3a7c6e485570a8a0f2423b8ee31e0a00f4317806b281e39d41048603039e26c494a844f0fbe))) (q (ReplayFast.packedGroup 6 0x2b123f2cf0502be1f9443bcac3168602bc64047e587ee0fe43d8cf39057a3d1a3d3c8831e711b6e4418f228c5302d41a28357044a26643458ee30032005c0178dc90db639d402986291e8e104c0f980f10f4e4aa478247a78c423c12314cee30db639d431487a70f530fec78246298c16155c1ab834d03b207bc74f8ebf0c6a072431485ed0cae03f49cb47a79dc61b6c73a860b1c521e9c3d2922726423d740d6814d1d7d1e9e078808700be3c1236dc0f103ca0a2c3f293051e0a017c1fd80868d1737240178057009601546f28e751b1638a40f280f10d16053c79c81411c961b6c7a3885f0fbe207c0a692fb1d7e0afc16f8f0523d23a7a36dc02f0282392c0af8f0500be021c200814d1e464bec75f82bf213616dc74f818923d20ea43f687fb04e51a2e0f287a524964a543008f5d09a2062e0a78f38816b266405a818b0aa615140d2c04b008e13720c5c0b51332062c34587a7005e360c44086db1af61ea422994111aee17f402a8d63034a492c43d86b51b0e079c31084030c851ea6345818b13320d141ab82250f4e02d444086db1af6360c106802f0f5250446bb80551ac606943f187b110ee025c07380b88f53155c2a283cf07ee11dc64046db87e626640c5868b0f4e22042408d6101ce1b6c3d44881841a0d141ab82250aae151444047a987c635da05ac34506ae08944cc818b0d161e9c10685570a8a1ea405a888188ea35fc228888087b31acc6cd40b58d160d141ab82251332062c3d487a7041a00bc05a85fb08a612046b0809701ce02e43d8882707b102d61a28357044a26640c5868b0f521e9c106802f282235dc0c880550842358c0d28d7b078622442408d61012e039c05a489180ca21de2408d60834b17f40ce820d03420694a1381e7052618e46c393031b2502d605a8d628f531e9c2ab8545009611dc3d488771107057c3fc487780960834a1488811dad1ea62a28557009611dc023820d0bf6114c3d488771c3e220607a8ac490ef114c2a2855708ee10bc6408e1b07f21ad471247a982be1ea43fcc5b7030d1ea60248bf50f5210cc562941d01ce03d407e8df28f531ea4640804902be2d140178bf502220f6441587970c82069473847a98096011c3d4863126051e9e0178d5d009601240238db51bca36a43d38dc50c621ea43fc843326051fe62a2855309b91e9e2fd81e710be492c43d8db907f21884321468b8d1636e4345818b133200bc3fc8d9f01d6222c6e286310f4e21dc200941e90ef00bc075888b1b8a017c04387a5244e492c4408da90bfa21da440c02f02c2058c92c80531b6a368c2fd83d525fe4c84a148dc1287a37423d3cdc51332005c00c834506ae08941a681d903ca07bc6d68da91106072430587a68ff300bc3fc84811b7a100444881d911012246954862f110303f46d648779bca4a546d447f981ee12046de468b83162664017834506ae0894078868b10ee1fe4440888b090237e2445c05f0be207cc2038621229d220602f83c301e2083401780971102222c76f805700aa39c4712819103ca068405ac7df0fc6003c3d8810f0169222e07883fb0db522062f881f3080e1884440926c8ff300bc078820d1e0207cc44587eb0ff209bc114889100aa386c2408def25823a3c0a0814d0c72490471f82df1d6522462ab854508ee2244769488b8be2155c0b0854d0a8a154c0b192272496068498092591da6114c20983d490ef21dc6f4888a90ef155c2a284750d1603c4106807b13320d141ab822510ee234c2008c8107c610e2469c05f00f605840b18f1f03e6473c20380051902496421c487780be03c422894291e3e015c0f991cf00091a2e106818b133200bc1a28357044a155c0af854506a61a2c0ce81910bfa079401d87df10ee26b423a88d30786017c08083fb08023b5c79580550576387c1498b3f18ce02ac087800e91a7155c2a2847503ca17f401d87e30f621f7c0c880f1041a00bc1a28357044a37fc017815f158a29e44698451285202ac02a800f021e387a6ffc009017237a62288ef6935b1ad40c5487790ee1ad4445c0f1041a0d141ab82250aae151423a8ac49113222477b84171df5222620084051e3521de43b805508a2134435a8e1f029e3c6a43bc6b528511ea62a2855309c51b3695980868d171a2c078820d00f60d141ab82250d9a509c55246cd831626641a28357044a155c0b085450aa6058c92c80530c1611dc36687a9035a138a3d4c20d1d0e3abc0ec94368d9b08340f787a88d1708340c58999068a0d5c112855702c215140b1868b03de1b3492c84770f532fd435984531de51b3607e8de1012e07bc078820d005e50943d287af0172114c6ff468b831618c4078820d1332005c00c834506ae08941a680fd03921b34305868b0f4f17849cb46db88a64262366c6b5068a0d5c11285570a8a11d4a1a80048d1703f4318801902c2058c92c860b257618a46f48eaf08a61ea484c462986a6154c42786da8317266400b8019068a0d5c11285570a9a0d342a283530aa621dc0c5824f0f4e1a2c0f281f303de220c3148e791e961b34761488386a6154c6d48dc51b621b363058635109e381a314c5450aae26642a6855310ee0d5c1a6818b049e1e9c34581e503e607bc3148477005e005c00c8345044a03c4366888308a63b4a441c20d15891b363668edf0bf64d4c22983fb1053) (q (ReplayFast.packedGroup 6 0xfc6288803b002215142a981b507e2509c0ed81d71b0e35cc305928903620ab426f43f1807618bc6ae809707ae016493443d79bba0f5c07380eb1ab90f5e6ee803b07e235746cf83d700e6369c0af81490ff237022e1c16102be00cc2e885c31b450fc66ee803b00b2057c07a80f11afe358403a80731af635bc6b381870b6e360c27583f1106a4d3c6fb8eee87e335bc31783f09ddf09e4753c4811b1d37de6ee8d6f007600441ab8345284e076c6c391250d7608926eec03b00de01b46fb8ea7110637746dc80e71bdd3a9e7538d9f01ea37ca753c0e701de36f26fbcda701ce377a6eec03b00da37dc2a6815f030e06141a68557068a13ac6ee83bd0b76121a6eec03b00da37dc2a6815f030e061403880110a8a0eec2de8eef1bba38460a28e109bbb00ec008815f030a061c2a2854d077616f4777806d1bee01bc2a98507069a0d5c038824d1d4e05146ee4df79b82039c6fb4eef935a3b3e21280909d4f05840af80e704622ea40a281291b4632bc18f81208077064401d80b511223b3a145c0430c063a9c1454ec79dde3b1c1fc840f1df53bbe7698edf08063b6a763cec71e012246307804b084a2242767c03b032215142a9888327421372763c3f71e693ace31092b49d4f48741ea4e818d5e0ef2004c44f001139b66fc82311d352cfe5858a8101662b0a3d7c6a1049d06462ab854d090e058c2ab854d01c61a8424240b983b24d72004c3f5007a1274881884700121ebc05c4095810e1e94913934d07a900ee01d80b5012a06443f1c5570a9a1ab424241918aae05842a281631b8a361c78f8f0100620f5c200805f167e1f8c1048e71032a496423984391dbe28bc01680531c4a4aac3d2808703b207bc0a08e9b03223aea3f1cdc51b0e3c7c78083d7167e10042ab816102be15140b187e31ce2065492c847308722d846408a2f005a014c0d38e25022233923f1c05f080200c43f14b3f80be1004018816102c6113c76f92591ce21f8e0f2934d02011d9e2c491b48da71ae46cd40ab810e4ae413c403b812a1f8c6c38dc501e200c43698f4b016a0d5c0b08345069a058c78086270156093c0cb8b3f07924964232802d043e015401d84d11e6a10141f18766967f3d2c78086271b0e03c40188edf07f61d9c441843a91d307bc75d476782c2058c47492a903ca07bc7388ebb00a638940a08191a87e391a055c0950fc6361c3698f4b1b8a058c736819701563b7c1fd876701c637e2055c6271b8a03c401880b506ae05841a2816307924964232802d043e39c402a81e50076134479a8405255100ee7128e71041207940c8805f078600c41a2815f06a63d3c15d8601052600ec6338b3f021e1f7c055800e9cdb1b4c04a87e31e96189c6c3805f1b8a03c4018835702c20d140b18e9b03b208cc0dc87ef260a021c1fd8edf24b2087c7388209283138fe01880371b69387e25181869b53189c95447e38d7602d2369c6b10169174601a80311b5109ce02982548313017c95386d2812b02d40c486b1012a09cc6bf83ff1af509ce71f8094831302540b081631c3e062492c82730826106476b42739afe102c6bb41899c3e02540af8e3f1aba35ac6bf820903ce174420a80f50fc6360c3fd8273075206242dc8d9a9c7f10642038ef69c3f025405a8e1f1cda106c20984071b72386e07881f30aae15342a2855326023b4c7848efb0412174446980550fc6386c26887fb1e1a09bc0a0871f045208cc71f8f111f563a3a736c0b50d7a366a70fc09502c2058c92c8e1f1cbb35dc1fc8d7a9c7b02cc55d4e1f82c6058492c89b18826101c76943cfa616091207dd29926b1025607d81f3079e0f5c4d880311c3e50840f985570a9a15142a99301012a418c02e805b1e123a3c07e8dee9c6f3b4c7038e609c3f00c41eb81f30c7e155c0b0854502c6496423984391c3e38b6a108ed29c3f00c470f8ef70c42502a70fc44f1869382e2f0868493630f5c0f9816102c636e4705862100be49646da803713610f5e07b80f11b790f3e07d83cf016a1ac444183d69c1736a46dc8e0780be473a1ebc1f302c2058c6e08f3d1df600c4078861d20c6017c736808724b24c1476d887f256903ee1e78d8311060f5c6bb8d5d01f635fa701c5570a9a12126eac06b07611d9e04b80e722010f5e6ae80b502c2058c3b343cf816a05840b183cf07ae35746bb8767a4b235ac0f390630ea3363c3578d9a87af07cc28880b502c2058c398872b0e4a1d9c92c8dd50ea237447638e7d012a418c02e805b1ed63a9c70182e107ad37560f98dd51d02025402f8f108ea313643a88e071d9d1d4626c86d102c6058492c860f068a0d4c3a886ef0566381e0b08149029e382c6ffc2e3026d1d9e2a285531d5e3bac7798dff1ddd0f3e28880b5079e1cc439587251c0e07cc3b34e078a8a154c6b98d931b36365c6ffc60d0da21d449c584dc8ecf4c24913887b256a4c24913887b048a1c941e785110a8a154c310862309b615342a98f091e223c5474787670da222926f4c05f07dd379632692ba968b0f2421d49ad82c2057c2a28553279a04824ccc1a7043d234e3078421112311941f448818b720eec0c447e58bb21a12345c4270c9118a630a84e2816b2664017834506ae08942ab8545016a372434584771dc618a46c580491bca39d43f288811e4610c42178f47213a3ce2440c0f5089e) (ReplayFast.packedGroup 6 0x76c74344fd80e213f236dc469259102d62ab854d016a13f4036807100de38e40ed8e470d5a123a27ed395007502d605a84cf808a004401d40b5816a02240c5c5570a9a03ce0368486816b22440488089085e10c403889ad016a076c71281451e6902d67088e9680c3133c0798f2300c2362c78284311e8e18842178f3907e6058405a88232532085c3928e4b1ec61cc40378dff1d7d02d6267818b1dc602d473a860300860fcc9bc406182be018479c818701e616dc79140618f4e133c03d818b0a2210ec782805f1dc602d473a804307e62f4427e8061010e1f8474f87a5040a01dc91387a9007513f627e8dfd00e61b6a27ec4cf00f6062c288843b17a2039427e8dc897a302d473a81d303d23a7c84d8ebe89fb062c77180b51cea180c02184cf07e6415c27e46db816a133c0798f2306ae0d140af82210076128406640b58db6004402780b48db7133c0798f230db63d1c218842d1b163ce45e8928924b12f4626786db1e8e03cc791842d1e7210c427e8d8a8db7062c26780f31e4615142a986db1b1610bc26d84cf01e63c8c36d8d8b085e3ce40498ebf17a205447144bd182c2057c15881208f4f052472546db899e01ec31f818b0db610ea27ec14f1c51062e0798f23099e108c7a384211e72062c3958f5c83173dac0798f23099e10946c584210315133e84e84cf1dc613f45e88dfd00da01cc3d34bd1997e133c77180f31e462f4407291b51b912f460698bd11d3e0d5c1a6824d03b208c45534bd189fa133c771909d00e201dc3d3cf051b16392c20291191e7113f684e84fd00ea37f45e88d8b0f4e133c77180f31e4646d46e480e5155d13f65e88d8b099e3b8c84e80f31e4646d46e4803109f92f463d3909d00b203cc791854d0aa601b4038806f110637f474f8f051c963ce4283862f09d6085c5e88b0d106a035492747a78f4e32fe0488d8a8f4f07cc7a384cf1dc6427400880f31e461eb41ab8345044a07948928e74899f42743d3807100ee362c72584cf03e607940f78f471cea453c75f44cfa13a1e9c0388d8b006e01d46fe80eb1e0a473c02c80f31e46021c3d1929924863d6426786210d6a3d1a267d09d0f4e3c1403a8dfd239e01c42678d8a8f4f473c84e8cbf1b1600dc27ec0f31e463a7c6c58f050f4e076402c862f0292392c0398dfd01d650bc27e4cbf9d3e473c84e80f31e460d5c2a6834d0aa601b403788831bfa09347828e4b1e72141c11884eb197d49660a98ebea39f3c141fb8f390db703cc36d509d816a4274782487390e64a528dac05108ce4b2284ed09d1e8e03cc791924108ce3b8c1fc80f31e4649042338ee3089642747a391b50bea188401b91cf07a949061ab834502be058c06480cd009e08828e7c05f10464a6497e509d816a42748dad3911b1542760798f23016a1eb47718037213a3a7c02e81d91e0a0fec317912f16fe4aa441a934f037208a406a92d71bf9427631a819701e63c8c05a87ad1dc63c141fd909d03ca4abc73a509d86ae05841a2815f02c6260c016804f0442129406647a981e63c8c3d68ee3006e057c066844b0f524c4a84cc04d019d22060af88808fc3180c02187b18fc24a52079c7b101e637242488357068a08847a7c55702be15140b180cd018e014423847b181e63724248855702c215140b1804f21321ec48da8e4a8f6312442ab854d090e01b46c58f4f213a3a7c78287b101ee07649678059010e00cc0a48e2909a63ce28dacf050f62427474f807300de37f46c581d925053d3e0798dc9009e12442a285571e9d3cf606984868f631ec479e511989a644623d8cf0507fe0ff43d8509d8922155c2a6909d00ea121a8a7d28922330504714509d81e637240b1804f092215142ab8161213349647a7c471259103ce05390991bfa3d3c88c909d1b16076407951199d3e01d401d4f4fa13a3cf679e8d8a81e742746c5805d006203cc7a78086a13b42646fe80a700da02d284cc0d3092222da7b5c4d91c513d3e3d19299225e3c1279ec4011e093cae2c4817e9e1b17c40f086429ddf39340a48f3c9d4f159c1b8874c9ca304c43818e509c8b47841d64df78a3204ac722449f87fe127a6eec15f03091fb60ec81f31d351b4e2c4932723ba4a1a1f8c40125d10f6601d801107e2358403a87ed068a0d5c36982251b16357410683d91ade0d5c1a68d8f049e08cc6fb46d38da61fb26cfc5570a9a1ab46c9c6bb09092fd6119935104f11fb601d83f11ac235ec03a8d6f0c5e01cc6b38d5d07ae007c6c381db0fda08cc6c78d9f1afe0ffc43680dd1b2e35dc31b8bf50c9a21bc6c985f322312fd601d83f11ac2361c6cf8d7f00ea35bc0ed8d5d0aae0d5c1a28545044a362c23a820d08a22fd26cfc03b07e2358403a8d6f07ae35743f682331d4d1fb66b08d8700ea35bc0ed80591af618bc0dc87ed0ff637746c580111b3e09ba1f8c3f11af537de892942717d53776106826e9b3f08146cf45d182be061a1f8c3f11b06034c2ab815f0a9a061c2db848687e3034c2ab854d090e00ec1f88d6f00ee359c27585110a9a154c2838d5d07ae0d5c1a285d1046e363c35882251b16083456345d180760fc46b780771ace14442a685530a0e034c1ab834d0ba206fc12986b109d635741ab8345044a362c1068c7302522e5a6cfc209273635aa2e8c03b00ee359c27585110a9a154c28383d715b1))))) (q (q (q (ReplayFast.packedGroup 6 0x62c77d8ef708123b4a0c5c18b1db60ff476b418b87ee0fd478d40b780c2133c05b87a5007502de0c583f3099e016405a80610a9a154c038806d00de141c1a683d7079e4b2412a846f047a02da1a6c34d06ae09345538a8d156604ac440418b80b2062c01d83d7069a01c41ab806d049a216c2e1854d0aa601bc28380611cda1ea49d388819c7208c46ef47a99d8e22443d483ff082a3bea42dc54d0aa601bc2838ad515b237dc54845c3831600ec03086ad10b508f60b1815f018e0814964844b016a040c11e418b899e062c04541038c06040a0c5c4cf00c21b6c0c540599106170c0038059110201841ec93631cba35dc2fa8d7b0c4202d42ab854d1afe499443c9299090a121c89782491add170e02c85c31106062a440c8830fda001c6c380590aae153407985c3a72200ea11eced31d164a0c6f540b980d602e2081c0430205016e035823c80b30fcc3f6800700c201642e183d91af6361c6b7806b00b646d43588d772752363a02dc0070b861fb41ec806100b610e22e1c42f0b86062c01d45c38b86018202cc06100b201c401d85c3808a1e9202cc3f30fda001c05a806102be0f646bd8d870c4201648da84690f4a35dc066804f256a08146b5887b2496217a02ccd871af618840cb83f3016a01840b0815f02c610e41e4805108de00b4067805909a6081410e8d631ad600fc2e1486d8a4e49c242fc0430c064a5242dc5570a9a01b424747ed9b3e01823d2c15f02c6031c2e3c67b01910f3e36d83d684ab057c0b1821d018d09260b1824900ea038a123c0212585040e1ea921d2529001e03080070206155c2a68d92820701843568006817318bc92d40ab8222059a003c0610156001c1f993631362001c055806107e64d8c76f83fb1e0102560ca804f0059001e00380ab01723b7c01b80b500c2057c0b18f0100be091c738821d009e033c081844b0129091e02f80b91dbe00dc05a806102be180c12380f701d63c7c6fc8469090203347a582050c4e3d8494a42478c06017c01b80b5048d040e07b86db1e3d02e6030805b80a211bc9644007815601ec05a8061000e016c0178037006a00cc05c849101ee040c2378e371c2e184410e81b304aa0aac775872d1d5d040e0af8163019e08747308e0d26c6134c21e40b990b6018202dc07b016a01840af8163079e016c06486db018e171c102821d105602e408145c788962f443f6405b879e02d407b85c70f4a021c02c805a8b8f03dc05a80610aae057c2a685450aa6058c913924b1102171c947844b019e081410e885f10da4c02440c0f7092201ec05a80610aae057c2a685450aa6058c2379363019e10f42688205043a217c9808e7d00be18842f98087226249922e3c0b51c590f3e03080b5002201440278881079e112c2e3922717a23b4c3f68e6101ee381a440c04f002201ec05a85570a9a15142a982050b8e492c42f930110da03ac07b8de10902040a2e3c05b0f4a20bc04380eb01ee13fc6f784811ded016e0b1805f00ba016c7478def0492038a1e7c15f019902e63cb885e800f02ac05c80b500c2057c07b83cf00be18840038f2708d21b6c066802f009e081473c85c39ec2217a003c621016a01840af80070fda4b24066802f00a2013c1028e610bee41a2003c62100be02d40038244879f02d4030815f1e123bdc23486db236a0334017804f1da60814732824524a2217a05cc0ab016a170c0cb80b910da3c2430e83cf016a01840b081631da60f24028802d0b8e0164804486d816a508242dd2c90fdb11a42378ed68173065c05a806102c2058c000802f000600dc01a803310b6171c88087ed00ea00b41e48e371c2e087412a80b91dd5171e2ab815f0a9a15142a981632602171c769485b82be058c77385c71cf11fb60af81631bd637842e3c46f043a033a2e1c5c30c4602ac05a85c71e121fb401792a88fdb018436d8e028b8f188c02e80b50466216a2e1c0ab016a01847478e070a1a396205cc5f309f502ae05a806100760f5c0088059116e01d403980b90b8602ac2e38dad1d1e38e475180310c424ba40438e930f464c1494c887f042e1fb44698e968b8f02d401d88b700ea02e403085c30156171c71f8031006636e46e68da31baa17cc26c8dd08b8f00ec02c83d7016a021c3d1881f0b8e08cc01d8059016a188c1eb80870f46207c0dd82bf25320d34039854d1e123934777886d07de051c7b684e71d861c5c4408770815700ec02c83d71b8a3a6c7a580310155170e01d8011135a170c4748f008b87101c6c540b9807622dc0398011017200c46d381470b8636c205cc3d7007622dc03a80610d5e3c540088cbf11d202e474d4d8b88323bdc1f984130fc23b4a65fc621080e0f5c05a92a897a317d41ea49ad807600444d6840711d323a42008f1e935b3c046dc84190826106c77b86b11c3523a6203840507f63cd44698ede916f504c45b86b100c11fb674d8ea3048a3a2a3f1d2230e991f862328e688f533a4c1188df2816b01846cf80b50fc2143401d87ed00ea1ea23f0c1f303ca39c23d4c0b50aae15343d4848e816b367c05a83d91b0e14340f38d6a8f53367c3f686390f4e49ac0f981e51c8e39c4308850d007600440d882ab028238923d3c1f311d114360278611043a06ba05ac0b5012210c43f144fd8c66143205ac7a7016a3aec27e81d71d351e9e05a84fd03e2) (ReplayFast.packedGroup 6 0x4e544cc4e398e8238e2974c37b02de02ec79182b2a5b31df41de50578086415a8eed1dd27554b3e343875e9c6f15e471b4e1ba5f64f4a33ac6751c354b1605f821ea58704a41674e8b8aea3a2a953c591074a1c3c95352c18b124a1a95cc56308a21d32959c077263d4abe93f85069c9b3ec40ea8ff087130e24726526d821a49b2023c04705654ab62548090a5570d943a552a78d3a1dca947c15f250738a41ad527b8a8a4d6c003526d814e059a11dc23b0ebd49a61008f269e033c04283526590ea3bdc31d824ea4b71bc489b52598d3a41a2928c595270d493e33b9122a48b0d8c1ec521d8b2a13ea8e8cc0901aa2e128e7ce75117d34961a483511a4946d66c9915fa3ba05f2347cd930d1e05f28a7c19b1e451a7e0fc83a70d3e0f3c77b863b242144669d592451e5544262299162a2071d0c0fe835aa2031a1c069909d8b224e1a763c5891d8d3c7e0628f1ea0d316543b850678cb21d2219cc5670e9908ee19c823b0599418e1cb817ea0a3478c3a647fd81c21ff281fc16104fa47ba80ac56706e240540b5501982364fba736c0d5072e39b280ad20d21f5403636f9376a013069c9654f6da5ae004496a4f6b87b6500a714c37b042638a27b1c0770391186632381a90c31045608a811b00593d862b88e9a9ebb0e3418d8e45116d3d6636e8f4f86fa4b627a5c37b06a20a8c10f417186f60ad415b81a902e247d42f64f47825e055276fc35106860d5c76f4f399a2e04ac5e149b5936a26dc2f64f3586f6047c2ba8177043a0ae2793c4470cad3c8e13e802c9c730dec8f7920304fe17b2716c57107b638e426d4d2980e234a23a8c36f0ace1d447164c3184ce30c278fc57902ed3c3628682ba9e131f040ab4e878e1a3a1a782c57108e13c062a784849def093c77582529ddf15142ab8f4f08e93b7e901906706b50e2e1c58ede9dd701d49ba4ee784d609a45fc4ee384c230c276fc38919613b6e13f835a9da70f2421a4ec781aa05fa30cc3e10dda1862761c5d30b9e1c6275fc3cb09093a4e1bd8e929d7739149434eaf84d6098c6044ea38daa17b274fc07103893a6e1ed84709d2f149c90a4e9384423a3e14e835a9d17047c0bb4e878e0e17b2725c5711c9539f625081cc9cf30e248fd4e758f3e0eb2738d0fb021a1b742704e6d8b0e05fa732c38d02fd39863e483d89cbb0e0406282249cb3031488445c381aa170a726c3050759392e1ed93dc9c8f04c471fc58702f938e62a784709c6f0dec08f80c502ed38b62b393e49c5305bc1594e258d261a642f6448b8b22122a70dc37b0352385e0fc82208d2b1a5434d85ec820307940804e1187ea440a3dbc73b0f6d23a62c688e885a70fe416940678c5e019a0dcc3ff0371127e077849e9c1b188c7864189880a06226b0c62124c9037620580dc8f6b102c3da46018886358211ec6010479381e02f92fc9c07161ca044dff8aee4fe2345c6090d1537f61b4915e9bf3079c8314df783da381a6f9c073027137be03193a48ce70db43394d938b12364a6c5c3951b1535be2c68d6e9bd716344d847ed86e21fb23d4c56b0f5137860219312820f01ac08341ad8c2a06b26efc36f26dd06f628081bc9ba3076c960486380d2218a6e6c057203137261bc938c9b8315ec9b34db188564e8a6d6c39b23be22d42c48d9302fa1bc409185088ce715943394da78aca0eb48fc86729b4739a49b1821e9b3f04740bb4d9387361d826c7c3710ace1f248f1816b271e43ea6c5c585207d35de2c783a50edd35be22184a3091535ae2c491df116a05f4163876087b315941ec4d638b02167a6b0d30708e534a603682509a4b09f44404cbf8afe15842cf4bd19b8637042ac49b18ad6128c2de49ada4f605f2474c4ab091615042de48b78b0e04ac0be489f8b3e49bc3b048838a6214bc1c786f7265e1d82440c24f04a6026c8e8485b86f6446c15a47ed8ace05b23ddc67b044911ae274905082271eec1d0811308d6349c34e84ab0d8d1eee1d0846b0ef6349a3d4c443094611d22e1c12902f1044e1d0846b1a4e2bfc32c85c31a46044c2ad856f0ada2d7c69480af06e21e960b687518fa222cc3a646db895616f2089c3a108d6349c25583a1022611ac693858f0ef612d629285bc82270e842358d270b1e0e9c65b8bc915fe03541d28cff070e34942c3813102fe1f5c3e0880d243e1b6c3bd91370b7a1bc428884f509f212d40c288a902ca4c8c0aa815705a209dc0198113225e4a643dd46db874211ac2558d268b870e842358d270b1e110c25184fb8d3a1212267c683224511ae1d090c488d312949a143d9815e05b21e7c3a70d3e1db21d8c46108d615621a6c60d1bc90b4e31080370bea146c998937885a30b4c19982d0849301c444f42178ae2110c8894067842e4cac033409582c2058c04a423d8526068a0dcc06b09f502de02192c4816b4ab40dc405989424bba003c7ed016e001c11e8d7f0492358402c8d8307b202d40308d87082a35ec21e80650c424d8c1f6900d1aed09562fa840f0761092600380b707b2018412480110db6001c05b82491af601646c180751ade02d40308d7f07fa17043a8424980b2001c05b8d8307b202d496b8229047a35fc1248d6f1af60ff405c4249847a0924701423d80b2001c05b8d8307b202d4030815f08d21b6c8da80cd005e013c6bd8d77040a35ac1fb90148317)) (q (ReplayFast.packedGroup 6 0x512ea258049056551a61d69467a3c24b029c3c6a1270d518ea288186a893077c7dd44f58a6213d2103c2070e914dbe305860705714abe2c892ae808f011ca24936f063e518a9b7d36f031951963068684a8c73b9c6188c7ea8c304bc0948bdea6df51241dd936ea71f1a1c0698250a6df4dbc023922f271d17862f085d90e31517e29384b728bb0f6c91a5449a8920632a2dd2f30fa951660cc8197049d515e13d9450a893061ca24827b008e5142970c1bf25c201cc12854478ffa511aa2ac4472225514e2c98772a8a30df4745944f823e4a72a26d31d059546769d5839b0b124672a24c187008e0df496c938fa892099c9c7544b856650cc0d75449973231d43698c9aa88f0944a0081bf00593b6e3a08edaa88b013402782b8a4af094c126863926e905ce2b89256814302840b954438dbe1e3280cc57906fa4062a20d3a1272a05daa1fc4b709c6137c2939362a87b214c2785439897e1562a1bc7d7286b1f040aa529da8664a74159468f8b120e6c347536f808e4dba347d1df116a1a3aa19c2b30c2a0adaa17c5950d3a50b622184a50909509e378850ea84b477c7015421894a1b2aa0fc5770cee1d62a0ed2dd117a1f6c45b54198e7a085aa0bc8b51b25504e3c180d0a82301cc09b540f863a01fc0ac423b872222d4404823b0f1d502e02892e6a81347ac87d53f9863a055a9f7c3a124b14f9631d8714a5b30e8496c538b8fa24e2a9d1c3a127454f367d98fa703d63ee29d3c5510a8613729d1c77d24b14dbe9b7825d04c22fe29b7cc0904ce317a9a8d1f9075926b62c389ac90af215c0ac532ba5ae00449654ee380da01c412642a586a20a941104eaf9d5e3b8a947c21d02ed43c687883bc853b0dec14e928ea6170e7c98552c586f6069c962530b8f060ef28e8c679239546d62ca87710ede1a8c74341718b120e6c13d82f3272e1bc409191b482d302bc0b4404782e2011c1cf818ca2bf0dc41ec50cf83de07cc0ec9154a0ef1a1c9d54f099e121f5a023c171008e0e840c64f278dee1d9a74fc37123d9011e0c68171075e05c41ce8047276e071474f8077073a3c9c1d9907723a22e140949054a0ef09845d5936f1811011e0b8839d008e3c9e6588261184938e633d8999894a1b1a1a4d34b1e4e17b2023c17107660e744cc817107664cac0b883b3069206dc5d5830700fe04a486d80471f9926668e88b85189e1d9c0948999112e41bc162907693334d44867417182e20632383c39b0b12457c9d5417182e24e8c383831f030e057c9d38e390c7618e40e186350eda4e3c0fc899902be01fc9854e39863e4dd401081f91dee01c41bd922f0d4a4e3c71c81a904421ab403f8ff103ce3ec29d3c3bb0e0d4c2e6ce8ff123de079c14e8fb08e0f05c49d18197030e1c1c0af93cd037e07048f88675274e4c2a68bc6f71a2d4f360b893a30e0e065c0fc93cd271e1a8491b8ef70bba18d403f831d112a3f1481f81e70ffa069c7d4530ba6161d043a185ec9ae71e9c6c381f11ae54f3635588750c763bda9d4c16f043d38e671c92baa74f263c03f831d1ae94e961fc8fd8a71f4e3c62753a382e24e6e3509210a60f0e6c983499986f626629cbc27b05e14e3e5c286d3184905c60b8818ca643029c990417182e20c7c9cb938f02e24e5c1dd8261175649643698cd2a72f0c7c6048c25170a0e442e187db117a4c9c62783bb24b14e3e1308cb08f4b0dc42b387a4a71722cc3a7528f842a0d6a2e3c5c7043d05c60b8818c9dc73b8c65d4309895212220b8c30906f60ef40b88635039201d4865417186f60c240c3815f077a1c1c9c5827b02e2302403f8895251e0d6c885831d1f0a039c7bd48959aea07c46c4417186f6061c1de8707271609ec44a807702e20bd244ac18706f60ef4383938b04f6046c0e4863b05ea098444a52778a7a150424748958246072431c85dd032e47445c2839702f21f6c45e88950efa313c9a18c470b2204cc93b848e912b072431c889521ae164435e80a2a717071403b938f181232c45d5936f80fe0c1c0948f9aa1971afc4c5c6b309111da61ad870d8aaa123a383c07127150c26184827b05e2011c3868c09030e01fc18e8d750e0d1c36184827b05e60dec1de818702e309840b8470786f609ec9b7417186f609ec0af91030de2263c4c591d1170a1d9c627873f1d0e1c343838769251e06a40b8860d04450c261bd83bd21964e3c6048cb117561df466983090df21d9c07780eb1f823ecc35f81db1f89435e94692d70449432e048938b00de01b49cb8c0919622eac18381292096432c07781db21a610c486b539784c230948e88b8502520c2c825538f84c230948e88b850efa313c37c8766a71b1644242538b86f64e849ca8089034e0acc1a8821e9c9b39347dd4f018b223c029b8c63b00ea07229b7d28f1d154d9e3438488a6bb01b49ac8088a6b718cc38a53598026038a9a8c5890736436c0be82c50fb622f46c9534d8b0e0e6c6c5813122bd4d0e1cc92dca66320243e3532f8882116a995c30722ad011e1bd806f008e0222991d1571f7607a488253218f3a1fb2023c1a7008d046e1bd81a702360aca989d17d21da051c7f752e9817e4ba24ccc99901114c2e8f8903f02c6001c1eb802d0cb2030c920530980e64a32983c1f9049a4844069868723bb477479553018c6a093a97fc1a910b54bf603893749333) (q (ReplayFast.packedGroup 6 0x551c8ca83fb235555367f090e3028242c2aa5c199044155261fc8fdaaa8f101c2099186aa8b2c6c2498b12aa87511496a55038cb2001aa7fca7f14f2096c53d4c5b84c6316a0b8c1711519513e1cd93eaa06f082c104903695632ac4a7f8aaea84b540c5474dc38b46219c8f18dc304f648fc77b863b0a1650948bcd17903de07c47f551799f8607cc8bc4dc3a89e0d6c77f8dc31b0a3ceca838f36a84b50945f78b8726be2e02aa0d3fb15e954fe303860b056954f6911874a9ef73dec07a8fc0aa773034a828b88913f160444f876707320e545d042a586f60a92a9cc97304d225f2a9bc3bb0f11542e29e950a97df2fbc5fd8bf7269a2dd2a9acab927f62aaa87ec581113d433e86790fd03b607c47d950fda19e3ee40eb8fc49c17174c7054fb7a1fa3edc0e78faca1fb07940ec90fcaa6715e423854258b064fac2cf839b07262194a128d1aaa630e5c9e6552f9cd20ae2a96c5830f4205ea9dac48523aa153c2a086850dda138a13ec27d276917962eb85e50d091f962e787e4a7d3160c9f4817aaa571bb415a55298dce44e2a93c55f156d54262af855d1631133621f83db07c21a12009c0130022038a262c4cd098930ae615950904d6098465b550995fe097c56a4c2b955e300c1318c2aa21344248b95429a34646dc2038fe080c350a4030511d86f64472919c583246548ee91d817ca79b160c9f4817c9d1f012499c42a7854e3a3a87fd0ff2a4e54240ea81ed2799549e87f81f503be4f32a84cfa903c243d287fd0ff2a1207440f493ccaa1345540e98fc4a1ff443487f81dd1f5d2ac624c849315612e46a848b90aa4b17b4a2c94eeaa47182c9b5552183f219d4a2c8348a72f01cc03a9396aa3f165c0c7551d95ae096c562551b8abe15745ed55198abe4aaa569c0bb06fa057c901951104264ba2552caa515a5545e2af855d1a5d545624c8d3aaa27477c943551186fa057c791d2031e460d6aa87c8130b412e8e07580ef1fc12e465c88ba304ba2a5aa86c67b094a3962a85c54109092df6a858b7d04c609ac5bb550b95222a5c12f8a8c96fb2e8c1308b7caa1354245c58263151d542612d82691521541e01880f1111554161cb93eaaa074d7c55055018932125c65e54ff892e30d2a7ec77d218953ee34e859500da00b475f84a9011553e62a7848e97d71b9c2714aa79026168a552cbeb154a2aec1328aa697d709a4131826b17d5315e1b083651595300628f8081093210725f8c30b15e12b4e5f88ad3158209645564bf197e2315c1338c00954b096c12f8aa497e309741308bf084730e5c0ae823889eb13d441054f78ae64a143aa54c983821aa412842cb873604a4165433986e21f248f187ed0672029ca6454618a3604aca1b88b6a89b15946fe42cba89a4b0211cd1df10121e3c0bc823905953ce6a308f38a9eb0e4ca6b54f38c2a1bba834c3a520d153c688582e6a9df1dcca7785eca6b301b49ac808a820b0ba40824023804600740714ea3a3ea3a8c2ac54ef848e009c0714105820a1b5c143531d87264c7278fc3811e3d50d609494349b3f15d41c080bf1b3d53b603b923e9d8f0e64763549987465262a75d1df116d53a67b3937d0ea5539e97881ab00923deaa72c35f0531538e2c88daca9c3057c10b54df86ca1d32a6ec05125a908ee45a823b0a723fe2a6dc57522255366a3b9390845708ac16554d78fae203496154d5a5821f5c40686f92585534e2b18820a9a319ec72e52c384ee0bf4961541d87365072a67c2fd0531533605f8176a9670c44a5944cf8706133aa65c38306b51dce012801f01c51a9e1d285950d4e1a8c3b942cf85fa0b3aa64c65904453d1e28d8f46a43348646fe46a78b2a17b474386a70ee51b6636c84bf050d525e1cf8375292d51a61cd9468852f09dc14b47e78a7a1f9aa63d4c301ea03dc7c154c5a10a03ac7f454c3a07203c47f442858e820a141ad54c18046005406454bfa3be22d488c54bd86ea19e43c194bb8ae648a2a5cc35f295d08ee13b823aa96f1bdc39954b58d96120436154b3a3f647f2a58c67b284122fe1b888b9117e090c73a423b8e761be411d54af871e52b618883aca957205445a92dca95304ac0aa4dff87920f2ca398dfe84af1a1c12b54a78f96201414c86dd0ae61d52a1ac3931012477c1658179036a034c12651eda86a1f2a121c37123d9028612180a0a94b06fc12654a383f24804a50c221293f013ca4ec60b0361526e3be922ea933477c45a868f06a24462a4bc1f9241622e43ea9118a92b182c11154938cb207323e9c7d3104152463e888b323f9523e2b3948523f926663508998a91b159c6fe548b896e522a905c3710ace1f248f1920aa2330e6c88c548b8de2142245dc277117222ec401880d0f360a6416781450e65391e1c98e46a64f229c410520b8fda482c3a65145a28a4c9a82cc05720b147b63e491e323da0a4487d531d8262161c167931d02f9522630386eea90f0e7c1de548591621e746fe5483802a0074044538b8ace0dc49c587eca9030894110947f809e44faa3ec1e703ca3f12a3dc3cd0792136aa3cc04f009a0aca68bd4791a2e347aa3cc6f90dfa355aa0bd417102951de00d8011019551d63bc922ea8e7009c00c80c69ad70e546b587c6a8e316241cd817ca8df0dfc37585730eb13cae1cd8f2aa8db12a43228438a8d715c423b854f09c5) (ReplayFast.packedGroup 6 0x2206a2c8880aa0b164424353e78b124f9a447c3f5111d18b6035862c854b0d8c152428582c20a1297fc60725fd4d469a889df2a0a25c29a8c85b07364d261cc894490b7160442d859ea0a3544c432501992ae507451a4f359fa6102c7f54e5986de1d2a714c55f0ac224ba3f9c5810b062e223b4c36520a10ae69a18b76854b4d440b641718fe60842050c597031a4f5c15286930d321a8435b86b30d5e05c405094fd0b2e1e0c3b48443203254cc72c811f09a20f949a481af05711da61dd837d02be14441d9876904f63a2c08f8f4f28a250cc3738bef1c5217b41ad83cb1273152c24347698d0e1da4a8489388ed31a1c98c90cf1da61da249cd3b52aba167c43291df116a3cd49438afc8ed324e42c1859f10ca22d49d587692a75543e26882b6a8ef0354a8253b58b02160c551520da41a4d7a96fc38d116d45e603b92dea0c70d446c7489f81aa418a3b4c0d518190a962cb818d07661e0c0c3837d0ba205c49a493b5014253f48bc84a509521af42968e8b0aea12dc08f859125d2227c1528e290ed1227e28884910b46219445a85970a5a164494e947706a209ec91f8253038a4cf486786f11da6227ca9a893901aa364c60653b58142432a9d9c0eb01ce03bc7bf41718b2e05c40c3498b90ce16820b8c1710d6e028425484a524ee53e42e5c11f276a3a2a0e3c5910a0d05c64c585cb014253f42cb90c50f0645e435786a10d32061c1dd83b31cb205c40e481c700ee09ec17a92af27663d3a980c5c50565262e050898a9ef303dc07a8f78a1f348ec2d045cba1f20284a7e859726021abca37878906e61a8435b86b30d5e061c2e883b30aea047c74585cb1db6543ca90844327fe54cc1f28e25032a066c1595521a4fe4ed2a87cb45087e0f6c1f183e10196009471253018142165c0c38575023e3a2c9809179094a4ed4a7cc54729f14ed626f84dd0dda4b5602883e8a2f3028424441718a4245e476983492a6a05c455c4f89a5aa3e240788ffea6df147c28a8b0c9747430c282434997464dbc07b8f8883fb17b40fe8348a51f0dec155928ea6df2e8c84053179fa655247f5530181420c22974d52f09c54b5607380eb1f014a0e2a7854109bd2deea8788bc90b74c5c432421d8b024cca050c597043a1abc35086990d2602845bd90f910b606a4a77827f1e9e061a804c1cf03ca3ed279ad3ab0ec62a441c88a9497df0654aa54ad386f6088480482248f7315ec3ac40a18f72087434986990d421adc35794fd28de028424185970f120dcc1d98b7b17de3bbc78283e515a52dee37686e729dd2b4e76d94ee87bb10e41e483dd0bd91ee610e86af29fa165ca379536898b0e3c3db421d81a643e4262821d09221294254847f0d7a1afc79a80e10cea44acaa881cb248215d408f81f92aae0deca7e85970f120e7c9088edb15a60d549d385110a5a168c43291df116a22543dc8ef70c764cf40918ed32a5a24e65bd93fb17111ee690894fd0382548449c89970b061ee2569c0bf23ea2b4a79ac4c5043a43e435f86bd08fe12a425284912aae0deca7e90d700ea433c76985970f120dec86b80d30b2e0ecc9cb8f350a22168c43291df2a76227c7958f6d8df22dea44fc89f2a753cd69cb807500e600841bd92150e2e18f42e88187023e3cd437686e7054a440ca924f3590b639a427044cda88a4b2a10ed0f90b2e1314aab94fd0f121334070839f030e51640fc824f06f6057c08f8e8b1b3e3cd410e92e905661774ab24f358d8a08846e19046899b165c0c38597098a555ca7e8789076643e426686b90cf619643b98e8b1e6a4b5c36e86e7004201cc03a93972696433c31e87171e0214442938ab10b46219443388b523c61d1c6138ff318a1133626290f90d8a542c6e184cd1cb24f5a266c5972aae53f43c4837b21ae01cc01087730026061c1d9837b02be3a2c26682a52505370e2a585550909133608f936f1d1644747a7821304fe0d2432283e909c2138c2a3955e898b43e4a7e84cd0922129423f86bd0d7e11f4a3785970f12558c0c3946f06e62fbc1cf80e101a6057c74592d528f20d441aa824f098a14846e191791da7157c2ae8c4297df550c74593d6899b43e4a7e859717de3db40c386c51d16133437586772a851336745837d01be03843628659000e1e241d99459099a3b4c221955b07b610e2769c7e525aa5594a3c44cd9d1615d408f837d099a4d8c26e83cd0a8e12ec01690192769133676984cc9edb165c5f78f6d030d2a262af856115113db6362811f0aea3a2c7b6846f0886121421c85470b2214b426e4befa9fa43e435c946f2602110c2b884691e0a4ffc04d83e707b64b9c08f8bef01c2453ca284bef8b2e1e241d9848525ae16440398075272e4cec2908dcd2a9a14847db8bef2ad2549ca9a55698932559e12e8c02a603165ca7e86b928de1e241d9837321f2558c934818728b2047c745936f2a864b54373801928f217b41a89300aacb0d4413d8ef6aac7165c7b69561830e3a2e1be8e8aaabf4cec9b5933ca23703240d3911b28f1557654a93fb1545556e9c6852c84fb12ec13e55598ac2157454155298102055a791c27f2a511946209918c899b10fc26683e30e8619447914da786da369aaabc67928dd5556477849311d5225644a81ef03e63af2aa9c51d187955461bd80df03f244ac110804f0191553e1b1816caa8f)))) (q (q (ReplayFast.packedGroup 6 0x10c4ae1d5af1dc157062a185510126136aadfc049085e4a4aadec6f12b0e5694abe40db80a6036aadcc71f2b3b1fe479f559b809210bc9aa5599885e023aac3cf570e3e3dd2218c431085a1fe4a9bc5510a86136a9b2c1dd26c91fe685f93a6886310c43fc860b0d6a0b143a183590e820d3c0ca86bf2a6e260c2f68635049e1c3475655378d7e54dc31a958383b23ab2a9bc60b058a1d0c3a081950bda01fc47547f98d6a1afc7b8470d8466300a218d59908623a3c2a586b50e190b161f995b92b0e0b1473487f92a6e1afcac25537aa6e10041fd8ed8aa6f36041fa8d788ff356e41f982c51cd2561c6be959b1da91eee2aa85430ff10b162aa85430f760b143fcc4730a1a11c2162d5b90f76560c162958700a652741aa9289217e3d3c3fc47bb858a561cadc84d32a6e119c3dd5537ab7a35f477c84171dfd0b16ac3860b07e60d1c2a1873d0e7e0d542a886490c621eec286949f2b3a1eb436382c509be0adc2dc9536858b561c1f9860b0c9218c431986352b72152c1a783550aa20ab426882f30a0a56f478982c51d6956f6ade8d8107fa3612adec401080a3c72aced5870f761434adc85550a8611c435f959c8f7715542a187bb1b9a11cc35d84768f770d641a387baab0f56f4adc95651b123c0c20284012b0e16fc790558bab1635f41fc8d78ab7b56e4add95bd1afa100c1fc8d850b7e35e2aded5b92b76104c203841b1daa16fc77f55bba54236042038ef8ab730fcc04845bf8b7e3732adbc54b0e1956d67818ee107ea3c82ad9d5b32b6a3bfc1fa8f1cab6b10241fb8ef8ab673b5476c83fd1db956c61ac8347035606c43088224ab5f1c9c38f8eb12b4a3bb2ad6cee50d7a3bd2ad5c71f1b2956a635b8f16aa1f3af4a83cec90e563ae29f1c03727c54f0e269950ea60b1404210471d8e821cfc31d82ef0e3921fe310805f278503ee203862101f510863a0873f0c761c4a0e5c61710fe3a5421081cb0fc236bca838ea090ff569475485f3080e017c6b080f710fe4c14043803309a6384aad3cef90832190a2dfc05706b20d1c2df55a58e821cf4ad251318c8644c4aa153698f464a649b492beab4b0ab4a79493987761c6a469c555127116fe2df88d30449568e2e08f4ca54b1d0439f87130e2a139c15f92a4ab431bdc7bb559f8b763c72aced5851e2d566e2068ef90d7e3c5a952d2a5257d566635f8d9c853f101c02f829eab2f054c0a68e22ab2b00c40198da4ab2705446b255918e4e3c4aac7c45307a956360a38e48ab17101c2098ed4ab13051c6c455879e6e101c6c242c586b20d3c127873f1d223c2c1628233195e1bdc65a55859dea0fec6ce5583ab06361477f83fb1db9560eac18d79080a3b52ac1c3f7082235f29adc7410e7e4d6aabfd57f1dba102c78e55818a961cfc2a885070e2d55fe20784151db155f676887271eed55eeabd83ff08163b52abdcef907f23b62ab4d5691d7155e60e58224aaef140438955759d6a01ac74455738e4e1c9475c55718e861d040ca83c90c2e17b2ab7c8a30e5a3d7aab6c6af1de955ae39887251d9955a63938f409ba337446f88de71baa38026e8d299103e374475292431d2155967818ee107f636226b1c5f50be63bb205ac3791ac5018e03181db046202d280bc20b202d023603880490119558e3098a8aaabf0fd422685fb07da00041ea40b58c4602d23cfc38f0abe1e7aaaec67b0d8d556e094928705fa50da92ac44324a9556601b85fb26f10746217939080cf0744033554b80de4c923fbc7f72a963f7aaa8c2bf23d14c8e99181dd03a23ec2a9dd53b2352462c20491aea1730a3414790b8aa97462c20891aea333052c7d247f78fee3fbc1fd91988fef0fdc2028fd684f301ac11982790fee09b2a9dd53b23320fd48de553b87fa54eaaa4c2bf103e47a2aa1c05d03b2021a9a9c05309c14afe31792be9053114c01e882926a554ee8c983f7235154d60389324aa5f15c423b552da39e4ccaa93c56909b553fe2a7854109b5524e09084e0a83f162c90a51e58a8e16f2878c37521e144e629085a2a24704a41c993cc9ac71e143aa4d258ade05da545c5690a4a4792544c5670b36488c87d487190ce1f248f187ed1d4e029ca49479f86ca358c87e886710e2478c3cf8a7fa5561c8c1d64a7d84fe1a546924a798a3a168a416c5970ba2085a335c3790f06493a263c4c7094a5562263d559151219dc5448561098e29fc1bc95590f06448a263c561098e29e41328a76898f1584aac84430cd62a2439e855b105a1a0c37593dd14fa0f6c26384d106be2a0428e8f1b0ab216545458f278b461d5ca57475984160012335c7590922158454488c3118e55642ad8f270b2a19aa793c7590922158446188c7151255642ad8a8b0cee4f741f28a751e4e19ac2c886f7150919ae221866b09093c9e54588c3118e1d9c06984891c4a1a84371941f105a0de4a7f475989221584aac84430d32121424485950b22034c53a8a8b1e4e2a12335c4430e7a19dc34993dd250a0f94a0f8e2506820d147519138888b19ac222467d8cfa1ba43ac552587364b72a56c35f295954863bc8e6aaa2715fc289859ea81b0da40b5540580ea5032947c39921f91ed60af829d0a864a3a0b4c56502d10b4e02f82d2893f019424f423d83b61ed201fc03f047949a61b494048d4b1a94934435786ae001c32c83450449) (q (ReplayFast.packedGroup 6 0x375c07a8008811b1d0439f82a908421c4c74e86372b4500f639f8f490552002a00dc621258d000602d87bb058a150c39f8551011a42fc26d801b000200f42278c35130e31141e98527104630fc40f86f707a203ec31080dc87a31d0c3a081950c1618aa07dc73f1eaa108438b95511d39000600d808d217e15442a184db00b61eec16287410e7e03ec36680010cb2113461a8c4507a2149c9138c3f10f61bdc7598f571eaa49c43624001a17e03ec36682c50f56036c3088f491ac221ec43c9227253200023d5d0bf0f5603ec3fc850d1b661cb46e347f99d821cb47a447ab9ebe14346e946cd8bea17fc7a840fba17e1eac3fc80fb0d9a14342ff8f5e8ff34a2430582c50a960d3c39f83550aa210cc8a38c3d26d6143c17a8c37183e4ebc3818e528d9b0b1407d850d1b1a017c01b935701ee1b323d5c60b058a1d0c3a08195099b1134430401b811a42fc2a8854309b6014c02d87bb058a0d540ca8f2d0bfe006c790860b251252740de8f4f1e4a21fc2298dbf0ff2360402f803726ae20ac3d5808701d613346fa487f8e861d04430cc35130e18ae32285ec8037023402d87bb0c563c9431090bf1e5a17fc02982c50c8621ec91393570dfe006c6c0462b858a18ac43f8d808ff318ac85f8053058a1fe415e8f208ff33adc7928f2d0bfe1884ab7887b244e1bfc00dcdbf0112006c2e246ff807a563a315d0bf1e5a17fc0de8f210c563ca43578f328c570b146ea8e9500e2378a0dec6b91e6503fe2e08f5a81f70b146af8dcb006e1ab407b8da91b9d023602d8e2101fe1eec16285430aa2138c9d380fb2b4a389c0468e1481ff11342278e2b0a1a369207dc73f186a31142938c3f05521bdc718408d8c42023406e8da4811b17d4162850d1c5611349d688a280b7016c04685110ff1023602d85112a6d016e37f81bd00b602343968eb8811b023421781bd00b61bfc21882c50be6188444a864310f21cb407d8d74811b1cfc39e82c50786124431581bd00b6188407f85b510c21bfc218872d011a3ac2430c5f312fe30ec61e8c390abe16042cd886510ce22d48f187610eba0cac3a6864b0c86403443d40ff80b606f437f872d1da1016e31584311eaa3cdc37f8741069e1cfc1aa805b0b9e1c4c38a85011c920bc407f959b1b1103fe0a38ebc80b718ac2188f550dfe3af479b81bd0e861d04430805300b618ec98282471c925664ac4405b9d7a0b1474e805b203a362202dc1dd254a18dc7a6805b1bf6051c724850101fe37ca430c6dd242d06f637f862b08620b141a7873f06aa06f47708f371d7a3d447aa90bf1c4e01044308f490bf64de441192991ad2359474e81dd257e362427392cc9acb05346b24d69837a10c437f8f371ea21cf43a0862b1eaa21847a494f3217e3b841628e27008217ec9bc88270ff6208c94c834706aa3d5c2da871b0d6e0ea47a688292486371c6fd929d040a09b4114823326e23a72430c6bd1ead06f60de85f50be256b20dec6ff1ad221ec43c9227103e4a64ace81bd1d923bb47118e071b2a56fc72788611bd1381e3108e06837b4a6437f862b058a065430a90bf037a38ec7788eb11c323b34217814d1af13b3694c87430e82260c2f6863b225e3a3271dc2c500034de400084fe9ad3567431086ff058a49ac32181bda17e188437f862b058a35a47668eb11c2a01049bc882325324c440de84211c76139c03483eea6231884162834f0e7e0d54aba8e8907de07842738d75259b1c5cadf82f09ad307d40ef8d65203a35c26b2d0bf2b3636646b281bd028635a2935c2c51d92190c711c1f503be36546f4d59b1d511bfe37f862b1bd2388c7bb4de99bd21bfa706ce0d1dc144863a0873f0c760b8438a4de99bd2388e2da89389bd356942a185511bd2138a706d26310464a64706863b225e3a72706c7410e7e1c4c38a84e705c24afc74e4de988620b1406d82ab0b9e0c94170901d1bd2362474e81d9254937a66ce8ead03c24a9237fc62b058a1d042a5873f0aa23b747a095a51e7e1bfc71180db0b9e1c4c96687148dff1d042a8873f0a9622948908e988c5710c437f8de90c56570421d462b9bd21bfc21895a5085e18acad58d888c571bfcae2862b08620b1499d80db0bde49ac9248e0ca4d7036c2f782c524d639249888862a4d756947a880db0b9e0aac93595bd1d3a208c192881f057e07648f4533b8dfe569490bc5430aa2138a6f4c6ff086256e46f495c29c1b0b140f986429bd337a4218933b2b7e56942a185511c1a036c2714e0d8bea0b142e7861124d61c7c6ca8f5f1d524d5c90b8e0c9bd310c499d95bf2b4a18ac1e185430aa23d446c485ff0d9e56f441184e301b6173c308926b1e923a740c9878d0c9637a47a655bd8bfe0b149ab533b8de2152c2a8850f2b7a4cec7ab55bd8a961bc42a8850f267656f2adcc4312b723cda37fc4310dfe55cc79b46ff8862572437f8de98d6e3d5a37fd5c908625714ae582c72b7e36241628f4d1eae1af47a485fb2b8e192c254897f1bd218ac1e186ff0b9a20cc7034de98bf618ac6f49311a62220ba163cebd0de2152c1a783550aa2392428782f509de0b1c61155c78e7e571aae5c4311d7a22540eb959b1d395726ae284312b921c9c768808d8bea0b1435b88951d8a3754217808d1d11572631582c5256a21e494c88630e4e38ecadf8e071ae9571e2548c3cab8b) (ReplayFast.packedGroup 6 0x36ec07b81f3006e569c748887d25761fec785826f287605041148df11c820b7c9db4031803635f2004c01b1afa006c0009571001218d431d8f032b223ad2004c0f7003600046e682052ae200247818eb51d2218c40f7805d17ea3c2a004c01b01b20004ab8861b058a3c1c2868dbb1d6a3a4401880090e4e08cc78986371e15006e248874300020f243a08617007a006a043c5b91271006e16280012ae2021c00d80f701b2186c07d86310c6e3d2474e850d03b2037495440fb81ee017c00095710c360b1407d8e9d031207bc1f68e8910624a244248e13093a053c2258e99084e39a207dc0f701b20004ab882c503b217047ad8f4d0a1a18cc0c98f6f006218b200dc49100363622043c2c501f6021c6b88d9103b61702043c63f000255c431e80d9058a1cfc02f81f3031206f407b80870062064c28680fe837b1e8caa49368832717046e7418981b23a84752850d07e236ba07dc63f01b20004ab8863701f607cc0c98ea11d56143407b80dd03123a640e587271d11064e00095710c6e03640de805f058a03dc0c99542837b18fc000861700660374286800b1c561c9c06d8ec083270b1496940dd8002185c018959501b6037207dc0012ae218dc82c8d990e4e35d415695aa81b3196406c40dd9b8e375c3938db281b30004248957100360004248861707921d040ca8e250d89023602e81d917e9019606d84de806f078431180f72261000e11980088003023403d800309221eec00082c51daa00dc781843900ca3c1c2868dbb089e07cc61a406580023b5401b8f030bea000c248808d00f610e41e087bb058a15542a5873d089a4f8c69d8a2b186a208c0fa81e11d6a3a44ad281bd1e1e3c2c325861d288500de04680011daa00dc00182c501b23c1c2fd844d07aa209c4438065040a4e1406e8f0a80cb000476a800301b23c1c226808d006e0b142fd83d51046207c30583c10e861d040ca8655224a00642f686330c6a01947898e911e1e4d941568eb481bb1acc78b40d980021ae478b408d800235f40248089000612442aa854b01e5014e99284e28007014c001800108623c0a032c61b0c6218cc31a8f0b1e263a4432586cf03261e32029c05300060004ad48f0a80b71cac3988ec880a7000c02986870be200041628ed5105236ec02d824510f621e491380652ab235f2032c0011daa014c2f882c500ca074477f808d07d642fc70e408d9daa3c3c93193a11c39019603680711ba1016e0008053058a17c476a88291b76076c0f98e91224e35f2029c0011e0e1af478b400983b203c402e91d680073be4000c00300b600040048f2100a63cb40f981f103b6360475b8e9526c24a8a029c1f303e236040498eb68013016c6e1800300b6182c00087430e82065431885ed00321d0c3a08631048e15542a5848701fa3a540ec80891b01000e029800100b60b143a18741032a0234004860b0c62091c2f68019224a1ab41ac83470d660894032844d0006382407e9583272a3672032c8d301fa3a840ec93951b1900260298009089a113c1e88f490a1a371a004c08d00b60374004850d1b8e03ec1558da0801302340298001058a0f447a480031bf603f474e81d900123622001c5fb00ca03bc24e888f108e21140018885244e4a643d9955f01b2172412c866287a3023402d85550a96121c155c00101fa0aac0f980091ae10aae0ed800081f715542a58f3c81bb037402980fb011a016c3dd82c501ea1b2c86080a706b20d1c11287410e7e3d246fd85fb0dfe083407e882319223a7494c92bf09ce1bdc9388f5481bb0234357805b0c22023400080dd1d5a0764756800103b6362400082c503b6075c75e809301b63d44ac38e271c1a3d5207dc06501d2384206ec5550a9606f2029c053011b016c6e14053811a014c770860b0e821d0c31880fd1d1a091c00081d91bc635e2046c05b11a5014e00081f103e6076c7588d791d1a01c442780fa801301b46f1400180b61eec1628001011a386485f80091dc218846b180531b6e190c43c929901ba4c346f640dd80ca13fa029c0a7001200040468e19217e014cad882ab1d623bb43968ee0811b016c000808d1dca55b46e1408d821a016c00087bb058a1d0c3a0873d0e7e065432c80091dc218842f8864310f202344c186c507a23b3495d8ef101ba3a321e8c5430aa218a20dec0fd090d023600480011dc2023407dd5af1de1037694c881f0786064c8f492bf0e021c0c3c68c510cb63112046c05b001210d432c87410d9621b436240098002016c004401b8c62370a004cef50d66370a000c05b0f760b143a18741032a002400d860b099a006c30580090bf60004020810d00b60b1404693a726f256944118eb7253205346c0804908664a4c9b58e4310c63cba046c10d242d006e000810d0a8615443148001058a006c00485fb0002010402d87bb058a1d040ca8f21089a30d44c383d50872209c0248887035e08149c28e251e990026000805b058a002479281bd00363c82004c001021a4e9c000810d00b61eec16285430aa2138c00d81950a961d042aa8743058a18540048527130617b434c84848013569430a87430aaa1d042a5834f0e7e0d5400486f1011a262462586f918460bcc95d8484811b1bc43a18741069e1cfc1aa86f70dfa265c61482f3007b4aec6e140098c2a0b143a1873d007a14343428205011a))) (q (ReplayFast.packedGroup 6 0x1f400783f30bba17541e480a90082219c06e85a3081a100420c86492311037620880dc8083003c1e487c923c601043f68ea7014e19640e68085130d02a60078085131d010600783f30bba17541e483ed00824614203808d8c924f8203ec07d0151020e906867280fb12441e4808300fa219c3e491e31d3e1fb487d8ea7021a029c36e81ca80fb168c288807c8107003c1f984910ace17742ea808d059e0ab4477851d0b46219c8f18821051609bc0508649130e020c1d542ad801e010415642cf8922003c3e482ac811b1244007808d055b219c53c408d801e0fcc3e482ad0a861514145808d24d209ba145c0210032022a046d1e31d4e1f243f6800f004200641e480a123163f5c203919b0d6a468410680f111aa023419c904722b109be46e915f13d1074643385a2837b16dc2dc85a70b5e3cc479991f4825b3c6c2dd8f42821f567c7a240ff811210da007c1d1001e14ac145400f801e02a6a47842a80fb0f241e6923507a20faa00dc277059d003e0de81d10036003c03e85a30a22128407f407d8036003c0e883c910ce1f248f187ed1d4e029c32c8e7c803709bc00d886700831f248f187ed08a63a9a00dc1bd2271003e0de913904de07441e4886710d21f248f187c11d3e1fb4753804100360f5441185110a4e291c4778e9f021e1fb446083bf0152003c03e812d27f2261a232c0af0f990fae2b8947a84df06f41e483eb2326062413781d10ace0f2c23290fb1162204c2d185a10a2215f421a86b3090911961f581bd031209bc2b384651d7e542c2be82ad131511960de83c907d6464c0e884650a221acc21a4465837a0f241f5919303a2179c8c6852724e21acc8c8871f231d0fae25481d083130fac2dd85b103110fae1e491931db23b5c212426f84de159c3a285d50bce0f2447c842b008e208437788b109c21e740868e9e84df06f43a285d50bce09bc47c842b008e1b843778165005600641e48111024242b2137c3c904de16e48c941bd83a2119424e83eb092206f21f5c3eb093a0dc429584cd11621e741ec88f8899b159c410842a893b0fac2888567099a0fb4433849c899b0fac2b384fb10ce133227dc3eb0922159c1e487c923c61fb475380a70cb2073426688650a4e0ab445a8a472a161a1c42c869d14ad1336288849d8a4e10a2232c52b07d506f65258571037910a6214859e88630e3c1d6431986320a921f5c3eb079205943a285d5005600642f3828b11f2011c3779492885723e402389f4884b16ac2d991f487d70f2421583eb084910ae24883c9086e15f42c1858112e212442f5802b00320f2c01394fb090d10a62c0857f0afa12441e584fb14c510962b384238a42167a1f6c3710f92478c95c87ec87a7233424b895c83a307441e98a3911d60fb4248849701fe28ba1f6c3d3147244e40e883c907d7219c1eac7c923c639c474f43d383a20a2e1e483cd0ad20a2c26e83d18dba043480a428b87920f34a9341d186e2059400c80270a220744517828b11d6032405783d90f921f4443388b3197e3a9c51c85b9079240b422685b720710b6e39f858f23e90ab61e483cd0f92478c74f90fb021a0aae36e84e2851714440e88a2f05560dc42b38a350a4a28e4145859e85570f2c2be82ab05b628d42928a390b020ab216dc57d07961614156c4fb14850aae0e88a2f055612441b885a30517219c3e483d911d507460e8828b055a255a162c73f042d0ab62c184a314710a2e0de856b1472160c4ab41d1851612442db81d114710aae2db8a388517159c1e481bd0ad628e4438859e84df16d42d6818883a30f242d18a8910ce1b743e491e31d3e1fb4753810d014e072e32c946a837b0f2c1e493ff08e619640c9c0a70f4906261e48ef31dea16a48fa40ff87960f241e6857109b63c1423986dd0cb2029c9c540fb8a2a28d206ec3c9082e10148c240d985b6224a05ac05f006a1ec2049cfeb03ce3eb2032c68d031900f6227828a803717ec37f4009841a2fd2001c56d01690006004800300363c74000957120b2019475b82ad1e5a1cac390803c80cb1ca4398803d9e5e18cc790401b8126019401e801b217e0024acb959280cb00f4000905900360ab485f8e1500ca024e767800080cb053c6ba405b9da21cc47ab403d8002373402d801b217e00240009059055a3ae401e8e6880b70d641a3846708ca089201ec4252b2e361200dc0010012006c30b80db0a86154426f401b8012000401e84232a1e000401e8423084a002402b80090035015e396805b1e7d00f600083470c2e37341ac87e12af1006e79b81531b110026004800120b20d1c1aa93c28013021c0018f330b7e0002001c00100ae15542a584910006006c214800880370004ab8801b092218dc6e140339e761cc47604031aae655ac7a0401b803600c4ab5801b2ad200c600180010c2e150c2a880328037000c00086170a86154400d8429006200ce04980648063000c000801b085610a479b8f03092255c430b83c9058a1d0c3a08ebd006200f474e403183ae1e542e08f550c6e3d3200dc4910002000c02b85550a960026079808e8007036400086170036002406d803101ba0004ab8861b058a3c1c7818e1d0a1a18c431a80331b763c2c0018e9081bb00c400086170012036c82c82ad0036036424895710c36373410283c9058a1d0c3a08f071e1e387428685f30066) (q (ReplayFast.packedGroup 6 0x1ab4a9947b18b3a210c43547ab8a2a04ac9e647a3a5be297a3abc75707591e5647f93f713751d4ea7e92588e9f0e0c33c94ba8dff133c6ff46cd93d2267c33989168c7b244c93489c281c700841e580270b2a1a7424780e30c7753f491745bfa282219a24ec55f0aba294223bc59d244a49a2215c15f0af247d21d5c31f07550556088815484e715842ae89228127219489c404180561e0c6e091cb0cf20e142bd86cd02ee09cc2ee8021003213540478089008223ac4c193030a4201fc0494041879210dc35d8b44805701040158783031900ae020802b239619e424e4333870619e43a942db8aee0b6a015c9290056287c02085e30bba175400c85e7004e23e4131826913a626d40fc84cf070619e40648224808310ac020849c83630f2c1e4867b0b7d01060d88a1f14d218f41e583c9008224a4199855b0ac6292c33d847686670c4437083651042452c45983331ce906c60d8849d936e23e4133898e836310ac14485d5003206c4144802b125223e41bb898f0aea12740b7821f03f209844e9449d87920f343ca84e280571bfc0b2802b003204843a7849d0dfe27d431e85dd0baa008400c898f0362072431d87952146073c84f47958baa179ca5e86ee8f1b1e0c33c93b88e9f12743a7463b87920f3436e86e10c7629a23a7c9b713a609644c7471fa00a400c147820b0e9d127624e898f06f21bfc4fa81650c7a17540158019004e06c43358a4b0e0626dc067819f0166048480147038cf2385a37fc289085518f6086863d0aea1bfa380d1eb28551bfe0c6810d079a0f2427188f9008e17542f386ef021a0ddc36681768c5b0e3c31646cd8032009c335878323a2032a31ec929022218f44fa468d870a05da331c31f220d196e1b28f5c8c7b18f424e461586e6185231ec3c9079a1bac31dc57309c518b61af94ab295d18ae13b82ff0dfa4c72314c57309b9186e39e815f0af647d230bd1f902d5185613d831f056d17fe491892f0bc6175400c83c9004e033c342891126be1984458919f2082204c22785a28be70d941c441d1825a29442f185d500320f2401380cf0d0a26ec0598673205a41043e4844d03a117c6069817a827b04f48fa83450eaa51ec0af85d10b57043c29585aa8bd70e3c87e413da8f60f2477a80011d0a010c2ff8f17068e1cfc1aa85dd005600842f383cd09c617c414482b5023e17ac1f9852711e61c4c411882b1eee4a643cb88630346395cac3813d05be10cc75681d31b3917ae39e85eb0b5517c62f885f30a4e17ac4f245f38e7e27ec2ee85e70e2656844f745f180023a141e48ef50bfe3c5c39f85dd005600842f3828f1da217c41f9852711e61c4c4118f772532218c72b813d05be44bc75645f18e7a17ac3708a3c8bd73c5c1e480210032022cac245c987960f347b98f750ab116fe2bc8477818a11da2d8c4970b4116b6937859a8b531a843db83991395003e2b4800f096616c216dc3cb07924f6a007c5ad001e023c00c83cb079a009c2df85a90d7612c416d88eb145e156439e834706b2000451e82211356032c33080b11b9516fe2d685b1801e16340c586b30b7916b604785ac884b04b449942db80420064964803a85a7057c2b782da84df295c9af89be801f0f2400784a7086906260008e771e923d6c6fc8dca801f023c0c48a150306247c137858d0ad216f43c2800e84df0b4c0478189142a060c48f89570b6216fc13782db0e7a290c51e8f2b06e2159c3ea87c9084916fe2dd80190042023c045898311d601fc6cd42d3811e062450a8183123e0064010808b11d60f2c1e483cd004e034c2c684870b62128c51780c9015e2f442df826f1aba36e46da82d31b8916fe1e48d5f1b7636dc1698dc68313023c01080190b7e12442dd85c904de062478b8f451eae022c1698d9c8b9316ec00c802702be247c47584a3145e03240578dd88b7f023c1e5858d0316121c34380d3266e057c2b782db12ae290c1c691dc884b05ac0868424801f003c51e45ad8ada15bc2d5ca3d025a247a27fc97101aa277a27dc58b0a0d13361cf929e893b04b4534442587920f349e443ed8ada162c2de40a98c9602a21f5c20b10bd02a631380a8811f00641f980210116023a1dfc2092079023e04783c9077e0fb41f54413954e22c21f6c6bf0fed0faeaa38405083610448c443bf811e0fb435f83bf07d50fb61e487f6877f0f241df83f708063f521d5c37325b1023e04783aa87d70f2498b43d5825a248a1e8c3cd25e90efe7e7840f1fb909be1e583cd04dd0eae1e483ab1fa63f6c1fa8fe087570f241d58401081a461a1d5c3c9231a0fec8d142cf8b060e4c87c42ada3ce39620e5c56b27fd062e2c68ebe825b003c020810f83960f2c1e6810f037a16e42d385af07ea3c5478b8558821f072c1e4810f055a062c24885bb025a0fdc78a410f83960f24ad984910b76043c1fb8f16855b0f2c1e483cd084a54ec137c5b10b5215620e5c3cb07920f340c4849101ba54ec2d985ab2b66062c2ac40dd879216e42d385af1dea3bcc8fa40a980d608cc412408f81ba0f24054408d88264e9203ec57108e5010600783f300420064047807d001e010404640a981523f3c1fe8fd0815310241fb8fd8811b0fcc2ee85d5079202a47e88fd907f20232054c3f30bba175405483f5081619247ee40a987e617742ea83c91f9e0ffc3248fd48083) (ReplayFast.packedGroup 6 0x43c1e583c91356290c51e85810abe0dbc096891f2a6610ac32c874d1162204c2af83cd0b3e144407d83d10a06071a0c4c1cb031217742ea8648831307443c182db003206242ea81af000a006401380cf283640e20e8c5a905b6062403e802b079210dc28881d1003217540d7800500fa00ac071826f03ca0eec0f18fc085b701f401580e303120fcc00785e30baa00641e4802700821a1406585a9086e14440d7800504de07947f38f7f1fa23f942fd882885a708fc06c426f906216044cb4189801e122406983cb090a16542be81890a2201f401583d305a6010424e826e85a701f40c3426fa7d6167c1cd886714e6478c13741cb801e178c2ea86c90d8a1e0c3424189879216a421b410f801e043c6e1417580420f249ca8436821f12a4252810f011e1cf451e89ab02ea178c2ea8685039628bc330818882eb12a4087808f000226ac35f86bb1d0a082c7b4410f82ea12940874175821e178c39e85d50d0a072c16982db07aa05d4217828a82eb1cf444a817487ab043c00785e30e7a175434282db07761b0a16dc5dd0baa10b432442d383121afc7b4418987923b94783800f1e920fe40c441cb8032009c06541bd8abe0dbc0c5c7990e9904f60008758821f003c6e140ff86b217fa06ec3ff08323f3a03ec00f01fe062a030d0090009003e03e802b00c2060c087807d0056018416980dd145215bc0af85ab23ea00041ac834705b61a1c00786af0442072c4a989a914324eac903935e801f043c06e807d005601842b7815f0b5647d400783c91dea3c5c79983f50e9d043e06e807d005601842b7815f0b5647d425983d51429037606e807d00560184169800f021e14ac52140dd871e0b6c2d5807d005601842b7800f0d0e16dc08781bd0b72037409e86dd0b5e229c45a84c5275614a44ab45af86ca003c3a48659089a072c2958a2e8b5701f401585a7001d0f56010801907921ad4045882485b701f4015806105a6003c16d83d5144a29cc51e838f0a52297c96e88bd0fb61e8c4b543d580fa00ac030800f0b4e186a16dc07d021e00aa09ec13d0b910186030807d005612c416d85ab001d018633187f900c20f5452840ff8b6e003a064c1e5039e079c7dc4061904e198c03e802b001e178c2ea80190792009c2d785a701921ac4342806123ea03fc059941481ff0f2407f8dcb089a36da413c66300fa00ac0078019004e1fe42d785a70192231c358892f0bc617541e486851222018433080b11b9647d23fcc07d095600aa3a7c52b14291ac6010803b23ea0d1c1ac8001043d198e03e802b001e169c2d780210032009c39e91cd23ea033c01d44c5a7561d8c2c28960836743d40ec8fa882eb261c4c9866112e903fe00785b7001e36f46df85af0b4e47d203ec0ff00fa05d42ae8663143105d626280ff81fe05d42c0807d0b2e1a1c35086b1008212740d946b181fe05d403e86870ff1131607f84c502e9198e07f81750d0e16041c78763117a204c89c41b396f64eac9a4876281ff1a1c0ba86b100fa23bc35088d9073215740d9885b0cc6008400c83c90a2203fa358c49700fa05d435089cf0d0e16041cc8763117a1f6c76383d28cc7555424b8499145d05d60d983c90e9e05d435984390b53008400c808885571354159417581c601f452b86b101c616a4514807d14ae15740d9859700320f241e68027104e40e4064804112e229cc2c186630b4227ec43385c502ea0dac8f182ab0e95209e07189050366008401380e7286242123a7c1b301c6290c03e8a5709260a2c1e487bb0d661bfe8c991a907f63fa2358c497120916a635080e30d6106ce07181b30b5228a435086b193be098c48245a9836601f435b86b10dfe1244262c687098a16a20d9c1b300fa1adc35886ff0922038c343863d0e9e1edc1cd8395129d1d3e4b886638b0618f450890510b4118f61b98662836701f435b86b10dfe1244071863d13f606cc5398821246625c231ec49100fa1adc35886ff0b02168443391e30d0e1edc1cd863d239625ac410894a8c7b1a1c03e84910d6e1ac437f87b70b02168443387c907321a8431e41b394ae175400c802723961d3c0678933036626fc05990410f67082c81046ff893a472c139450d8952290a27fc58108ed01f627f844b07960f2403e87b30af21294a9984730d5e464c8d491bf104e1884423850d000901f603e82db0d6e1bfa03ec4ff01c61a1c1e583c9084a160425288490ac21edc2d0832b10ce1f240b680a700f9212625280e3084a160427f868707960f24497855f0f6e1684195886723c61d3432c8f04908f17d402181e720c113fe1e583c9092213fc782484581a6467227fc6ad0cf6196424882db01c61a1c1e4884514e624142af8499148610d4350851109fe4d42422c845117a1f6c423896b11fe3b1c35089d8908f211445e87db1172478c2af874d06de24fc46a8ec70d42266a422c5810d0e4eac3b183990d422512421c3cb079254ba418c975130e21744c943eba7761f7c1f545ff800208820e8c1d10bfd209e1e4919323520fe48df4825ab165592411c36d041a05b2212c42514e5207e2c0858312e11fee0008359068e08823fcc2730b021edc2d0832b0736219c46689091cc225723fbc14d21211f8696f91e1285510a621485a28f770f243dd93e107f21f362038fd08f770f248c2808d23491ece1e583c90d6a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xfe0008e8506b20d1c39f8ef507ea3ccc35d82211ed2082c5fd400d80d2019c7ab8f17001a152c2a8803f0c664d6c14f82e3057a141a01fc06900ce3d5c78b800d0a96154401f81e90a0a143c75682ab001301ac34593350c6236747b884011e661aec3d68f691bb603c4004403f9e2e019c7ab806904923ddc01f81a11e8a0d3c1aa86f918460bdc31a82bd8d160aaa0d0ce571eee0d3c1aa81071d5a0bdc1648c22807f01a40338f571e2e003484d8ead0df247a43f5924b007e3d1420281a11b3900fe03480671eae3c5c01f82ab857a561201fc001007e3a12124c0671eae139c14f82491eed00fe26884d31eea00fc71a429f8e821cfc31987128493019c7ab8f1700d2139c2748f450a5a12ac7998dc307ea18c43458ef480d31cfc03484e704923ab421095a1187909260078f1700ce3d5c03487430e821cfc1248f710c620a7c2f68a3f09ce1d0439f87132b410a7e0008e850c12181477a83eb1ed10a36127870c8493170478b406980ce3d5c78b800d186e09247b8862700d220d49a781e9223e3ab20f4c54b0aa207a2034d2bf07de3ab4034909b1cad09260078c3700ce3d5c78b800d00023a143a187410a96154431889810bda17bc3048ef5016e20bc95f8ead03d3426c890850e80cf3c5c0488d9d080e000474280670c420a7c27240678002079c742405ba606138a029c04b252500360068ed100a64d6c7bb87230e523dd41558f4480a73b440008741068e1cf439f83551eae016c396957d1e8a3dd42158714801b3c5c007800d032e014c76880011d0a1d0c1ac8741068e0d540338f570c6a17b430386090c0a54fc7ba95851ed20884147820b18c9019e76880531b3a019c00682ef2af9003615f8ed100023a140298d9d03d200d41a7873f06aa3ab417982f11e2e47a43f5924b001a054c7ba8f45051a14040d182a90bee3d5a033c1471cad014e76880011d0a0d641a7835503c6014c036807100de38241268ead1cae0bc411882c317fd014e033842d085e150c2a882ab0862092402944318e820d3c39f835505e60bc43199576855700043a083470e7a0d54155442f885a019c00083470e821cf41aa842f05570aaca44442fa6b63ddc76887231ee910b67688067051a10b2215c5cf05564b92146c0011d0a0a3c146842b1ee910b67ab80671e2e000474285f71da2078c21684d11dea010c1fc9010885b3d5c768872d1ee910ae26a8e3480cf019c75687410a961cfc2a8842b114a1412215cf45085a3b4438e842a885b3d14768814b1cad041e00781970e861d0420183f71eae3bd431a86090bd9019e7a280011d0a3b440f181071cae3c5c24d80670fd6492c0d0442b8e523dda083ced11e8a041c3f788330fd6492c0008e8503c63c5c89781a180023a141fe840307ee3ccc7ab8ef50f5a22446ed81a11ed1041e0008e8503c63c5c31791e9020e37bc15f8229112e3822214c34f06aa1bc41799296884b000474281e5039e3674a9a8eac87ab0c3c3f043d3896e149426d43d182ee137426f80510c26118c1f443cd89924cfa1e5c00f074607e413d91f1207e058c1ab9479005a4e5ca52428b8742514a139c3170636303a137c00f0c2237920d8c00f012a00ea087c01525f101f603e810f206a1134815410f88a2114c8c6407da37240f4227919680570d8c1c4400f801e01f4015400f8b2e003c0c640e3a79e219a047c58f0ed501061b18430804f21942d14021873a043a00cc39f2421003e02081b100fa00ac071881f0846219c8f1800f14e625c441089fb003214848918a10803301f401580210032023a007c02700fa00ac02081b101c6207c2118865116a477c00781f9073e219c8f18021003244644b58ff91042253c4a5808f8c7a0224050400f8056003c2f185dd0baa0f2c2f394ef0912123c25485910a5a023c1378ba525ba28d20d8c02700fa00ac24e81b11c5105d62c085b081f716b47f94041a97a009e0208027118e2444133890c804f01f4015852100fa00ac0138491008203ec335827302ea167443387c908ee504c36641758056038c40f412d8ef2445207dc07d0056038c0209473004e12442128581025a2444497855f0b42219c8f180fb26be19644218922821f0c7c9684041851601040af810f0aea47d403e802b093a15f401384910b42219c8f184a90b2205d4296808e87930e6c45b404180fa0102145c15f021e15d48fa802700fa0f242ca85910a5a023c1458a428793128401342db8abe39620f6ce4d03a607b48ae428b8942164480c426f81c614320d7d24d03c6079c0e79154825b158409693f30f2903ee3e491e301f61e54497418987421db20bac9ab145e4d7c51e4027831206bc013807d00560f2c1e4866b01c626ec4df855f0b0204b448885792a6611cc32c81750a22167c9fd88671346478c4108747133e074636e81cb84f60c7c7a741af8312003c1e484d7001e542c1e4818927ba196424480d3079612142ca8027271a01f4015866b02ea14440d7896b0abe0dbc3f18428835f14440d78a5f14c606f62af944e835f04ac28893e90a62157c93e86f714e503ee3a68ea706de2442013c0fb0312003c00c83c9004e031c26b40fb8312043c215857d07960f24a99865901f6023c288866b00fa00ac0de8499051606ba0dec8d5037a23fa0d7c3c90f761ae437f40fb80fa00ac07181890cd6) (ReplayFast.packedGroup 6 0xfc6408c87191232145a1856309fd06866518c6504ba2b92031c071272200041ac834700121cfc02986af04421a1c02b80330a22150c39e8469007e31646408c871912158c1cc885b0b72321202bc009001a00cc2aa854b0a8615440d0807100c6015a0d0c00b001a18fc44a95bb2542209401ec03d001200cc2da8511001600041a3873d0e7e0d5426886bd056a134c02f8c1918362fb460b803f0b02119c42e8c1280a70024005800d0066144431f800106b20d1c1a78355012222540d095bb104a16d435b84d104a60ad4069805309a6017a029c73d0e7e014a0d0c00f0012002c00680330c7e00040488895032e14443a18741068e1cf439f8355187630f42dc8c390abe16049fd859f183e219c0e091e30bda2084a958c1080c716d49c893252442061a02bc0710c7e1fa403140539832306c5bc81bd182d00de85e82f5038900ce019800d00161d042a5873f0aa222940184033801a014c01980371b0a100c6be40378836101c77f4033801a002c00080530e7a00241a38355006200dc02b803280cf481c6c9405789b20acc971403780ae541a019c00103421cc46c28e6f1d323b742fb80350c46019c01b80330d7a3c720d0c0011d72397c6ba8e891d62188c02e825500ce3b143578032820f00040d081071cbd068600081eb03be396a029c00d00160d3c1aa805305e2560401840538a861544aa5805309b904f697184dc820f07ac0ea8e8882030c0ca34405f8002017c72f8e7f0522383a02fce2f051e0a4c70a400d801a017a079c63525f902de0f181cf1d1101ae2dd818680bf002c04880011ce63af40f1834706aa017c15a8f51051e304441280011ce600f45f6820b041201aa02fc0011ce6362401a8ebd03c63c0c079805f020e02dc7708603029a04047138dc7027a3d5482b82c6827b430cac64107800239cc75e81e306b20d3c74e84291eaa4a9431b828d1e9903ce6c48f03104a10142688f36816f00043a083470e7a0d5426c861305661bba035cdc726c63d22005c00b00d6002205ac00103ce076c72d40878002079c0f98d6c80d70eec2dd871a80c755ecada402f83ce073c74e400b805e15542a580f300161fa4017405b926a250412c893a805f002c01e800d0012000402d806300d600147398e771ada399c07b81f300be222c017846c80d701acadd81e717e501ae7908f491b123c0c07b85fd03ca100405a40638d5e370a02dc00100b64d8c3578063000a39cc6b68e671b5639ec0f983f080c708246e38dbf1abe36ec07b8df680b70004021805b01ee018c73b8f491bee3c1a031c05b01ee00fc0288001041639cc73381f300be11b202dc0011ada082c6c64043827a3c9201fc001008600fc73b4043841608246e5403d80020d641a3821f26c603fa005c00d000200f47398f211dc2180c00582050086362420680f703ca02d4781404386b20d1c000821f040a39cc3018043016e3a740e792950fbe3c0c1fa93ba8017003401e8ee11e420024035800d007a00240058087000239cc0f28d89039e3a74a9a93a68017003401e8ee1000239cc3018043001600243a187410a861cf42a8808700b61a142258de110561e5c0d182890dde136a02dc5430aa2501a01ec00b0012000401e80051db2180c0f386af1e5255ec02d403d8016002403181070d5e102c00081a11cf6079c01e804526aa022c752806d047a38020d0c001034206e40ed8e5b26c23a0c39280871cdd06e630e840b0a8615440dc808709b506e600087410e7a183437782af258e383a0d0c61d0816079c88b403d800239ec01e8dce820f002400580630816068408386af1b21041e0008d6d03ce041a0d0c0090016018c20585f5000207cc0d086af1cf6492412241a1801203dc6fb81f3081617d4357805b1e15041e2fa805b80b60912034c0f7155d018e0008e630bee01a41048db7020e3a340318d79083200d401b40639d1a000473185f7008a55ec03193391bd9041e0008e6300d208246db8107016e35e2083c001020e398a034c0011cc601a46bc810781ee37dc76a406986b20d1c0008069043e398c2fb81e70d5e3ba405b8e8d03723b5205bc04526a901a60008e6303ce01a45f9400b801a00240008359068e08840058e631dc23b9410581e717e63b84034c0872afd002e006800b0a861554238800106b20d1c11080b700d2187c311957b020e1134640820b1d06448472d41079e5e448474a40b7801200041ac8347044200347398f2104161134640806b8812021c79b40698a861554238800106b20d1c110957b0bf600040338005089a32040348267161501a69d6864280cf17ec021820b2845002e0008f251cee3d2430181e70816019c30f8623001644847504067a56a016e05b887a807f08346d5400d80121acc00486bf1b8500260338f57001a002421280011d0a150c2a881cf1d5a18d402d400d8012019c7ab80011d0a00fc3458635001900fe0078f1700ce3d5c004860926d63ddc2128e3500023a143a187410a9615447a2850509d200fc51885ed0c6a3ab40e98d9d00964a4c0a28e56807f3d140048f1700023a14083800d839e3ab2004c06900ce3d5c78b854b0e7e1544006803f00123d1420283fd1b3a3ccc6d884fd2aa612c428285171aad00260338f571e2e01a401f86090a961cfc2a8868b26d618d47bb8ead0012395c28784ef1895)) (q (ReplayFast.packedGroup 6 0x443c104902684db0ddc1b988c311f6236c2b394851d4d0486003920306ee0dcc1ae80170052065401280c709ae0484158826d121625e44c889730fda159c08887d111660ed438f42b18052005c0908197032a099c158807f1f1e073c7c844d7802e007c04444c9802e007c012815f018e00ea262c19903360dd45f7950306b512764f886e114c9126e47d86e111b5121e1ba80170332065401285c717dd11de00b80290306048214fc7c923c60a7a239c165030911b6004911288d30e54a6b92c0888b51740b7928a8797163436d434382be1cf41c292028673267437089b885632674088890e851f057c14742a38e1e21d2147c39d06ee480a136c973015a242a0d4c66503521dc429e854924520d0c32b41a9867e0d2c91485410cad058e0f39266819f1c2c19c4095874607e4129815f07020d6c140828304de02ec05f800a80d74ecc7bc8f8701e23ff202bcb250df22be2026c04d019e11c426c8dcd0569014e11483a9040a01ac1ab8053073e40fc0fc837306a651e40ef83bd00ae0adc15986b3012a3b8c0ca83cb25b609b46b99433051e1aac96d868702be15342a98163035230a437e8c4a851f15342a985050b7217420d4d2db03523db2136cd73000e365c7a98f111d96101c31088a3256209b20d4c6870a9a154c38394970246143c1478e510352309a147cc4903531b940d1416396762ca45988707269a048c2878b3680d7014c1cf81f906e6480c8f7806b02c606a2146c28d1f3e434c0a6908e851b0a347ca814721490a360a181411f81058e1cf8373077a01ac0fc805302c61abc81f81df017e4f5a0eac0c5030d06a68ed81a9009e0a3a0d3d41d1a41058e03580a7073e07e41b98edb00a6480c81f83bd0f061e1c33a81a3008e48dc0ef80bf018651145698b23150e1b7432c938a80d7014c8f8839f23de07e41b9821f034e01ac14680df24ad04660238b0e80d70dcc0fc821f073e014c89586111db6480c0d1923700ea006202bc1f900a60dcc1cf80571e960d5c1ad405780a60e7c81f81f906e60ef402681df0d660e7c1b9816f077a01ac0fc811923b60dcc1cf805305460d6c04a854502c6155c23884d31dc60ac493d8bef079605bc1de843d0ba21dfc02b88891afe360c20a8d8680af0e7c0fc8ee30a9a015c86787a700ee359c90a93b082c70e7c0fc811923b60dcc02982a306b6058c0b7911a80af015c5bf4119873e014c0fc8373009a40fc74081de81ff03fc08c81f103de3eba08cc0ff221a07cc7d440ff83c651f202bcc3d1876525c599405386e60d5400082b3073e0d64029821f28f20ef408c80fe80a70dcc1cf83bd0f0e0dcc1aa800105660ad43a183590aaa1d042a1839f077a55840b78057019a094c126805303aa184c35b847081ff00041ac80ff043e1abc0ef40598b220162218ce4502f910be2b483db245a14ac2a784dc885b0804222442ba55e122409186870e0d10a6163876e884b1c2c382800c8843160c44f426f83f20934900826f043d02960fc80bb01be02921f8c58f0efe0e843b743ef8cb24cba1f5c3630c2e01021efd1df0b490d3625b92f48673164c3b542f586be52ca179c687246d0bc6253931a85df50dc0be421b8f92478c74f91f30e9506ee3bb837f0ea901762c7856d0ede0b1c3b84035806a074c02e88730375085610a821b06b50b8e04d804d001d0b26375943f28dd0b1e31b92290c9a00b2161c58905250af63e388a7053d0aae1ef80c108e50a7e3f68ea7014e19643d442938736477c45a8f2b0ec6034c3438d6e8523162c3f8424b8b0648ec2ce400f801e092a147c00f14f907f600781fc851b003c8a74257801e544212ac00f29ed045600781148493003c3534245801e511a11ec00f1c4907ee00791b483d7003c3fe41e9801e3b7a0f3c00f1d0d077e0078880812b003c04a41d5801e0d320dcc00f2695068e00786948343003c9fe418b801e199a083c00f2471026600781fa80a7003c95d4043801e4a1201ec00f0a6500b60079274801b003c2f6400b801e00b2004c00b00a600240068107012256ec950803d2b1500ce2af858121fa167c195953c8013002c0068053020e00cc00480990e7e002c0068053020e30f439e8c3b006614441a783550abe010c37882f327f6307a021c73f001600340298107187a160401985110e7a30ec2af859f10ca22d40218359069e4a3c3ae82571805010e39f800b001a014c0838001187a1cf461d80330a2200241ac83470086087c5f9803f06de196403180998b7230e2031c55f0b02062a021c04300160034029810700021cfc61e873d187600cc28880090b7205bc02b8c3916660ce42af85812535015e026809880870034029800b0002041c00483590e820d1c1a7873d06aa0acc608805f0dde18341108bf300861adc1279567155d010e005800d00a600040838355068e0acc608805f0066002439e87410dde18341ac822117e613442aa854308e2010c2dc8ab11871014e006863f0016018c02981a11ec618e40918057112a1cf461d8009006614442aa854b0346034c24285b51872157c9f48b7e8347014c0d08f630c7256da0d0c00b00a600242aa854b069e0d5401b8075091e1adc243406380e2015c0298009001600cc288800106b215541a3854b0a861cf439f83550aa2018c9c8821f0b72370c2489325056648840d086bd08d2) (q (ReplayFast.packedGroup 6 0x8be2ae85970ac22cd482e8c2d00ba0e140af85ab0e7a156c25b852722264bdc97a8447188a1c2c3bc802c833712dc29381c6825b1de4214812c83331cf4a7041978eea493a0cac8750d5610b40f3405d8abe2e1c0c08c5100ba507462441818b2e04de9d1818c80bb157c5c385611672057c769805d18a2017e97b82b480bb157c2b08b3902be0b14769402983f25342012c7570b3d007e3bb805c802f16a400b805f06ea2fbc33c837517de196400381810332065410f8487018a009400f89d51382276c46b89cd06d6158c3a688b11026060c0ba89d0803f007c14785d70cb2001c0c081970bd2060c3b986ef026e00a447a8963093a03547024137845e08d46f340298cb208dc09b82610052261209bc8db12020dac017c52100c500a60cb8261005e265200fc659000e06040cb801f0052060c09b8773033608cc46f8a0d140228141cc802e8467065c1c8823704662564464896d005e258a11bc19714de23ec5268a65005f157401742338cb204a41c882330abe160c0be87d523c60a9411b89e68467065c47a8a6b01aa1c1c1199048854b160c167817d092e1f5446d91e3046f0dac3a6419b93aa235c4e689c50a9a27444a08563092e0b3a012c37517de06640ca821f090e031432c80070302066c11b8199032a0dd410f80c5032e00942e287730a960ebc1dd84c51d5a08c47044237938a276c36989408337066c0ca8025063e4c020c0c19903361cfc1d0835a81730c44152405f802e02e402f41038e7a532a064c0af0f4902e605c88d704d625da05cc26304be233a02fc017138e238c130897c805f125c3db8233046e02dc35e906c802f017c2d48199032a03240b28181002e288401787d111663a9c32c91db291e2782017c567033206543f68dfd014e47dc4f040178452065c00b8199032a16c41ba84cd0ff6002410f92cb07e6112c237802f032e06541a180b91cb6040c74643439cce040c76a40c98b52065c06481db8d420062064c05f0b52238c48c838117de25f40cb8017003e01fc04481db039e032435c8fba83b7065c0ca8fb11f4e1ae40ed405f8b520c6c02f4181832a16d202fd34103020d0c99b838117de06640ca821f018a09b432c83a30bba14cc1b2805f14dd17764b38959129a17cc2b18769102d0d0e2d588c306860e8c1d388df12021b4c46445d5874e0d6a299c197285614cc40b8a5314de478c2b194de8b5300c42d488d08a6714cca15424d832e0664127824d0d0e21122e4cf2b046e4eaa2e3c565054906ce0d981cf03ca3eca262c4c50061170617d827729c916d61c187028b630e7c26245ab8b560e0c33c8bee8b5f028402345ad86d20f622d5c0310b5354e413582671349154e294850a8a9b250409489c4815702b4055402f86ea065c00c839f17de1314356802e8a97066c0ca837b0565114e40b86dd0f92114a1dcc6dd0771150e8e792dc89ff163c27f453d8b1e4f62299c81523be22d4264450d85f6140e1b28e790e9514062af836506221c0441044ff8ef626c227ed2232a251396a0483ac89b314849fd44d78a361bf439944c99e564e3c9d544b58b1612d224dc5830a4211de2af859e88e31e0406844539d3e0ee60868a8a876b149490a4339815a059a15ac009042d09b61d38181832e06643d741218af61a32063c3ad11421cd202dd417008100c6018839f0742031c2f4803107420e742ef871502420e7c1c38197003e00a409b805b0b1209b44bb86f9025243341188233030109b60cb81950df204a486381cf21990486018839d134225ec1ce839f04b22712063c9bd13b6097448040b7846e08cc83740b589864e0202fc6d31411013629582f0807f12bc74d403184da0484018804d016e175c2f4873d0dde005c012800900be031c01f86590bca1d44257891509ae3cb407a8dd280bf0484004826d016a00c42a5873d0e7e154402f849d0abe1b844fb89470a421604a0e859f13d621942938dac80bf013401885d70bd2048439e86ef032e065473f8ea91eea08240e783bb1ba605bc02f897884db048405a873d0e7e29bc532800912ce507497b8a5a816f175c2f4873d0dde065424d88db1cfe067c46740b58062048400485d70bd21cf437785430aa214ac23b84de809b065401885d70bd2048439e86ef067239fc0cb8ea9039e25ca018c031024215541a385430e7a065c0cd8195004a02d41de82b505661ae435f84d9023e09b40268471016e00fc6d589af1cee114c73140b58062048418f80b502420ed439f89bd04ce24021dac5e90e7e177c38a8197032a0ed475681cf1d090ed60cb8199032a1acc35c824f076a39ec72d8e8304661be44e243b5832e073c7558ea10df2082c4d040b5863e02d2018c121068e1cf4017826d063e00c2136c9910336065415a82b30dba043408f9015121500c639f8995068e177c2f4819b032a1c544bd86f9016a3d5415a82b309aa00c205ac97b0bd21cfc2ef8715132a1be41dd8f76805f065c0ca80b5005e39ca090c1210332066c1bc826c824304840cc801f03360ed42724121899204841b989b90bae17a4377833906e626741bb890f032a0ee480a918322a2043485c412182421322272c35b02be139401d412187720ddc09084e5032a08343d944e5802e009406344c98332066c136c4c906b504860039203024209b20edc1db1f5d135e370892a8563) (ReplayFast.packedGroup 6 0x152c14988ca85ab15a416a468d8cb238b233ec69d08b9152e25382930d1a1a544b4867d052614ac2b4854b0f0e16f22a5c3710ace056c39c83c7078a15f440887c70a96457c4ad468d8d1a1a5614989508d1b1e14026467d8526195e0c18906803f0e1400f446587820f14922856508c9154e2b685528c9f0c6c020453b8a7623c2149c2930ada14ac2a9c78105e114ee39d855285830b0422b442b82ba0f1c1e2853b0fba05f2149c04d05261dec538873b0856154c52e442b8b760a4c3bd8a710a5616241cd842b01a605fc3b387db0de222f483b84a70c4f4e649c645a98b0e4b7c28d87d7243e1872149c77b052614bc2c4858714c216a4498845386e21e1c513838d0636139422986668b53060c513831b0cce205c8f192ab10421b744fc842f823e2a2a149c77b0526060c1d48657085e189a2a9c3c30a3617d4321442f8a5619f4a0e8123283e2492149c77b05260614217838d06ca1a340b785bb02ba1ce42a985fb0ac6048c095831b0cce205445a852b0ade0a3c2d44553902e1a2a217c6571236289c39c815d085e478c2fd8563023e285c4f1836b07a6507450d43d387b60f4c36e816f0e921964975442f8736154a149c77b0cae1ce40ae83c7078a0a4c513839b085e1e2c2a9c8b90faa364c0be88b70de2048c2a98a1a885f246c2b7852b0ac6285c2178f6b114e53ac50d42938ef6193c29586950526061234ac38d0e7205741e383c510221e2c40a87d50cce1a9c0be42938ac615bc1c6877b0c9e14ac34a87db02fa22dc09186a70cce205445a85a91ed60a4c53046a78786052c8574695903a1a2e18d86668c9f195c39c852b02ba0434327868b0cc61f548f185fb0ac610bc1b2838d0d1b0c6c218442f923610bc50b84ad07b6517406284e10a9e269c36e8f6106de419a345c64f0cae0ea40c186270cfb1ce40ae94710e0e1f5434385fb0ac61794490464f8a5605140a1864f077614ac0a281430256048c086867d144e286c2c58a8b096e4c5436e8dad0de22264399467d8e7214ac0ae83c7078a0d94a158815116a20442b185a907820f0c1ed91868b53295452285a9266510be2178a168ccf0d94a1546578e7214ac0ae83c7078a159c1b888110f161f1c40a88a70faa3a7c6fe874b250e043436e86570cc604ac0a1942b1516286a331d47102fa0e345134657821a195ca3889f90c2a283a32bc14502860eec327c3c322d5193638792f48c8705741e383c50b0e146c3c5884d0c3918e60ae83c7078a14ec3ee87d102fe03a40b6462792361dfc49845f58bea214ca92462386ca0e3453f46218306249230fc3a5003d18761e383c3025613ca189c07f06260562153c3732579084e10982a68c373a2c08f837d28a2084c1594617a8de1bac78641dda2fe3fc40ee915c868307e41a0828104424804027800a8c2715d408384e28c0754546a84273863a09ca2e4d1df116a17222ffc6790eea472a0bac56302e917f66fe9331003517ee1e283c70f1517de25191348beb14c429786f709e117ce2b8901521f604344589321268d17b62b982348bd30e3c1b2879f0abe0eb4394872f217608722bbc55d02e9005e1d083790aee005a2f3c4ed09d2434208cc11919d117962c684a320bd178e86890d909d24352096c60d0c9e003200bc017025908ce00b8232846b005c11a4237802e08da0cac01703290b8e00b82e282c7005c0b14425802e1092163c017058d007e00b801e812b005c04a400f802e003a0fec01703f90f7600b83dc8b57005c7514255802e095208ac0170229092600b8248847b005c11e41fb802e07ea0f5c01703d5079e00b81e68373005c0dc41a3802e068a0d0c0170341062e00b818a820f005c08342ed802e21ba021c017008500f600b803c805b005c016400d802e0032005c017001509b61768754849b07947dd403183b23ec200bc031002d078e0eb81e31f4d005e126801704ca099c471424d849a16ac467424d932224d4018897d06ca17944b9825b12ee09b44ca824d0202178a018c0310bcb081400b45e3874625ea0e9d32322ae44440e98fcc83db07b4726910503c245222efc5251bd517762b484b30a5616f22ebc69d24a116c609194268a1312dc29285088b53162ca4545a59b9a4d4a175c2eb05ca0d6a2a6c2812779152e2a48547251649b4a2e45338972495228fc51f080e10042db91be8a3f46cc20c85b723510b9e1c287b885ab1dec2de42198432084c173410b85be0b54085416b86c6205440b91df0f9216940a2816a898b429c0a08fc2896b165c82e42458746091201fc571007d08560008214855715e415542c98ae60b221eac35f07a90236205808c893b15a425a404d8ad201320d4c77503510a462928290890f0dd4a4343d38ad20f4a1a5c5770cf907a61a581e8885b00046b6442980023a121f9c2ff11750916a2c824483fb08f40fe4391872653521a1c30b1e8d0a76000829c859f181497f42a780020a9a152c393258507ee1d281fa83d30d640f4428f87b64cfa11bc593084a1dba117c597045e063211ac59304670de41d0812c845f0174335805d0aba14bc2cb822f156230d428f85a310ca477c45a8421180a0634119839b28ea3112119d287184222dc0be8c3f02461644a908c451b261bc499e422f80ba15742b08b35070a16ac2ad859720ba30b41178c3f283a31141d085950259)))) (q (q (ReplayFast.packedGroup 6 0xcdc84b417b825615fc1bb88cb0aea05ec745817712920434147895b0aba06542cf428f8aea0ddc0bd8177021a3a2c4a4828f032a168a147c49109320a3c4aa417b8afe029c0bd895b018a24f41338936832b21a43e08313126d05ee1e083c50aba125c149401786ba005c1e183c70afe13cc90f88690b3e157c0bd896907860f1c2bf84f3243e21a42cf855d03290d2e36e815b8dee056a0cac95b0cd625420bdc35d07860f1c2bf84f3243e21a42d1859f0abe15740bd801710aa1f140ca89690636055c07b88ed070a065a0cac35d0afe0f0c1e384f3243e21a42cf85a310aa1f1418d815701ee220c481417b8afe0f0c1e384f3243e21a40bd891b10aa1f148e0831b02ae03dc462417b87860f1c2bf84f3243e21a42cf855d0abe2484335892c802f0f0c1e3857f09e621543ee8851107a05742a9817d1c8e51c419b83b90ab615742af817b1262246c490892d0b2a005a0bdc17d072e51c40bd81950cc629543358a70832b034c1e083c3032a1074600823313ae293c51d8595246108ce2ca8232832b288c4fe89c9142e0e141a58194883b0ddc47688e111fa0d2c3bc81fa86bb023c1ae8a6d011e25940478553274628721aec08f283a2592160c0a705271ec422b41b793e6023c02388f6815706dc168408f8896023c14980ab0582284c50d8a270a3223944a88587025618744288855107a1f74372817b092a034c2eb8a16858302ac2258293078e0f0c9d18a61148225bc481858702561464279885110aa20f43ee86e502f639b424a80d313ba29542c6938682b70c5c39940ab8896023c14983c7078602ac5098a1b0b0a25441cd812b0a3214ec45b40ab8156195c1cd82c10156056c2258293025605f43eb921f0c3a060c2e542c18156112c310415b889616142c4895e8157056c0478293078e0f0c160841d0b0a1bdc23c8a1309fe285c28b856709e2288c42687c9011e1e0492791cd01a223941ae89a70156278a23cc41d05820a4c28f851b0a1211e4335896888f30f0c0ad85f508f1147e37b83c7145a256c28b839b025626b2284c58502b61cec1e383c50ace11e43c58517117254944aa441d8582112c522895f0896023c50d829314661cec2c4839b11e2148c040841d0cd6297220ec15b07820f1c1e183c50ace0dc43c5863910721072160c15b0aca0b0428d847889ff112c04782931426286c28b84798e760f1c1e183c50b0a1bdc23c42c18e76112c1498a3312be0b04478444b8a4a114c04784ff142e112c04782930a46284a160c4950b120b02225c08f0526284c225849511c90b062b282c089ff0a4c229856b0012190a229c78707a712ac24e42c187820f1c1e2815b015e0b021dcc3c707861a5216ad1e30f923a7c1dc90fa811f0a4c1e9808f0a4a28cc2d48954811f0f4c149808f145a13fc520838f06360b54519858b13621e0451d8365075a205425b8dad12a90f4e284844308a616e42db851107a60ea40c2815f0a3e1ac490e896e8a130f4c047895a88a7163422985690db5114e1e9808f08a6256a272c6cd042d114e14980090b660ea432183d312be145c272845312dd11962c5850887a70e34047858d08ca12ac31185690b7a1dec3c08a55149e0f4c52284b71b5a20543454465875215ac149800908ca190e2218ddd2225119632183a9030a148ca86826908c9147e2c689b10886128c2b5829307820f0c00485592a0a17948c584bd0d4208f49ac86090a3e3f7a366c3c31df51a9e16182bc8c870ea40c284430ad60a4c0af85230aa611b447846238a22023c29285531489172e4928519123914ee93c84f28897112c2dd83c3235d112e1e191a2811f112c04784538ef6163c34e84ab2a1616f2225c4ab089615a4047878126350f4e28b83d2889715a4047844b0526163425585bd0a7625bc53887390ac60d9418d86432856298440b84b708a6478c49888210b9627e229dc2930e76188c4aa853b1475188e047858d0c4625a429186cd096e36b441b86a711f9188e1c783650c461624291831b075a206c41e88cb0d4f1254372462386ca158c1c7873b011e0f1c1e286230a460c6c1d6881510223c6424a88ca8c471cec1e383c502ba1ffc45e88b1103a188c6c9453b8b120c6c353408f8a2214ec292808f14c2154c4b744659366154c49e408f8a4a023c2888465124a154c48344658a4a144437f85530526255423288ca8dff0a4c51988f108cb125423246e587820f0c040841c811f112c292858f0ef60a4c1e083c30d3a023c3b8833f074a3b0c8c584d307d2014469246cd94ba154c4b446c581aa275a212c60d0cca109489b46b58b12204229dc5110a761494358c4e512bd14ee2c4873b0a2214942a9831b0d4e14ec52e46a782ba0f1c1e285632796199a29dc553239a26cc134853a8be7196436e82e68aa7161c30e927925bd0b5628d84e48527129c29582d50526154c4b4454b87c6500a2a1c56d0f0216f2272c38f07a70f1c1e185850dee50f496e42d58a560f4c149896f0b1e0b520c9c3db0be61b7471694ff0cb2064c94543d387a6152c1f5c38f06ca0c6c2a143d38526257c2a5838f06ca0fac2b3856306360eb440b91e3096e152c1b28293120e256c1e9945c87d7152c1c7836505260fac18d83ad102e478c3a586dd15162084483811f12910fae18d838f06ca0fac1dc84e48d2b17ec42684f28a97) (q (ReplayFast.packedGroup 6 0x2c72198c3c106e6525c5638083162a0e7c198886510ce418ca5f43b99042478c1dc444b8abe111e1cf81f9085752fc99344259b920e7c0fc8683297e2c543e3944c878f1e0c1e3441f8f0a034220ec3730f0e0f1e1e09486867714841cd93fb279a43f419d8af6878b014c1e0c31f07810f0e2b2839b0b8e35acaa743c18da62bda063c0c70bfe2c7a063c3650b1e0e3418d877b0bba2c3455985230c82496c06343b995d2523c542881710ce52e424d8b03070f060c58e435d8faa22e46c9947106771bc419ac12300410cc62b385810b3e1684288851d0922064c586432f8efe18f20b2d3992225023e18d8024802f005c0b2808f030d0b261638504836f14440db42378d4608da160c37904a90a6632386ca851f12dca7141a9863e014a0d0c3630262161c218413d8d2206a2072c7210e95006e22184a12719005e072808f002e0b04072808f034229b425b80170a22193404780e512ca005c0d08a6d0b26249c2ba84b70a22281c1c9812906160a3c11a8a67027a043408f89f304ee1b841b582991002202400d86f10a0904f6072808f124e15d40d08a6d046a299c00b8523146e04f447b41a181ca023c0d089648583146c52c41a1811e039400b851b14b212dc2918a370592249c28883c10342299c47b804713e60b04198945d07b612bc0b7919301ea40b20d0c08f01ca0b2400b80d113e6249c6e086e32396146c52c84b70a2206841c88a070e224bd2164c08f031a023c07282c90f06299a164c0e5011e2594072808f002e1d6c3a287890a4628dc28d8a59124e0f041dd88f7008e27cc18b813d02de0b0419884af07b6408c07a9162827b023c0728047096e249c2ba8745002e144410b813d25e90b06993815d078e0f1439d86b4856b0f442ac41b7a7da122a0ccc7630ec21a1c378862682f702f4060800a81db1b8428140e58a42005e00b817b01ca03b40cc855f0b021cec1e383c50772425c19a90fd0de2157c2cf886b107a06da10bc575096e10720dbc3c10786232c6008955096e0cda0ccc73b12be157c1dc418f8cd60632076c01701da2974072817b031e23c40cc8a4507820f0c3358677143651bc1c789ed295a0d7c40d8f27107a12446008e4b146506662c0873b03320b04086811f036e27b20ccc49711e103b60bd80e50b021cec0c78217056a0b144a483170332256c16482c1021a03b2164c49711950ad60af9419056a23b41e083c325ee0d7451642b58e7615741dc4217831e05ec072815f12d2085c02f8a4e842f05ec0ae80e50b021cec1e383c50aba2044432859d092e23f20dbc31701db15741e083c7078a166c43288671022200c420832f067611542f9829881cb05ec0c78017011e29640728317036d0396147808f12ca23dc02389f301ca0e4450340e5811e03b44b2839b0b12057439d83c7078a039410b8811085620dc09181410b22263415a8e97146d0ad61e083c30c82107a10bc08f0aea23dc25b815f042e500c2718a37056a12dc04783311492299c24a873d0dca16448898447106e010c8ef871128e2048c2874217811e15d41bb8177096e057c10b84df05920cc4533873d2226111c97a871100850b267b582b4842f15d40af808f0a4e13441648a670662118c23640e5811e03b42ba88f712ca057c1e083c3032a03941988a670e7a0b2437186e92226111c00687112732134485540ed811e25940af810d042e23dc072c15d0e7616242fd87d51e560f141e388110f7a056441f808f0782065407280ed08ae292210bc08f021a25942c4811f13e6556c503857502be0f041e181950662299c39e8591222611240838135242a13542698dc1077645820cac217088612943a08009007e062c29383db27e105ee0c78017011e05ec0ca8a6714b2109453643378a4e4bd2164c1210af650fc17342c5823e0b240904195831e0e1c0ca855d002e05ec162833714aa10963ba91cb084a370219bc387031e065400b817b03320b162ae815f14e20b145274195870e005c0c7817b032a29c44b488fd0772448c19b8a0b27d60a8c3624195870e063c2bd8195046a25bc48183c10786160c1dc859f10d620f46008a410a4e3bf20cac387032a289c47283c7078a25440ae8583212e0cdc9f580d513920a8c89189fc883b149c26f4195863606542c1896f032a160c2be818f0bfe1dd49e3893d04b6250a1c3c017031e05ec5308a5d070a0e1c50d841d063606542c1895e883b15740cb8a44870f063c119c57b046505ee047838714b205ec4af4387883a0e1c0bd896e870f10740bd8387274625421c3c41d0636157c1c38817103220748f1879b1026537c2d186590922112c34e94fd0de21b0431f8734889753f489b438786ca0eb41c38752883b057c0478a6d0e7e107404793a3143a0d944b2838d11ee011c4f9831123f6208220ec21706610ee61e383c502ba160c84b418f802e2494047892707820f0c0c7855d0abe2484496873d118a1394293891d06bb126460085a3107621a20c7c08f124e063c2c0873b078e0f1484b815d120d063e0c7893082f7160c0bd418fa746023c0c742c18aba0f041e282c102410cc6047855f0ac629220bdc15d078a0f1c39c855f0f16219c23b4017802e04ac0bd8906832b0f1c1e2859f032a2194198832f10210a4e2af84fd104105ee1ae801702f60a3e047818c832b0f1c1e28025066a) (ReplayFast.packedGroup 6 0x112a1a0d15f0fa222cc3e388b5015e2ea45f191fd07322edc3d286590c7a1b1c1a092ce844f109468d8ccf0726170a08dc02102364e8c5b8822707731a842f24227965e16241cd804116a23b1c3ed88bd0ec61a1c2f2411b808200845b58b2f27462dc42b1878709560ee45a8839f0d421b2436386050da62d7431e811b114e089ca5f43b9965e4e8c5b885890736158c3c38ec70faa1f6c8f188bd0ec61a1c36386590e9a0dac5ac863d0da62d7216ec2ab0309064e256852b03250aae0108183055503e679582dd01f10aae01083b908f212c42c693870886115c15581eb0a5612ec22244578b1a4e1c35080e1088612c42b7815f0012156425d845702f60f9c923447988f20ee2245c0f5200111e665c950d18fa09740204477874a118e3bd9258877300842318041077211b663e8267185d0ee65e6853d1a6a34b42b1815f070207e41dc88a710421b4c67082431a01118e0208cb904c230ba22bd065097607aa22ac3db0a5a4a0a225c26118950086010818c883b07e4a5f43c586063aea1dcd1df297e4b041d18d00867f005c1b7839b0abe16843db886510ce22d48f18d931cb21d3436786250bf21974407411b90422d62059c31f0165008608d80212746355a19ec8211829046e0c38021067a046c19f80412746160c625807f0772346c0949287060e1f5c3e0852102ad0ee62af849b10ce478c4108cf9063e09ec029945087573d6472c433f80822f8c3be93c70afa0cfc34f8386867f0eac19f433d80420cf41dc841d0abe010406a8397078910769d18cce87734e8c5f1433d8042046e9d18d588043061c02083b9004235540238cf517be046c66581f9073e00a46a585630855046e0238cf517be3b1c3ea91e31042158ca868d4a80430ee40c38041004207e41cf802902361074a5f833c883b16045ec817510ca22d420e8ff9178110760d4833e823700a41cf81f917c23534a5f88650aed00861dc81870082107408d8021084a477c19e44259d8e4b0465740218abe126c432886723be22d48f18ec728e2364c41081230de20084652411b830e0ee42c0804117520e64a868bd90aee219445a87610de20d04020833f0c7a0c7c13d85af0042046c9e9441d80822f846668ec723be21942bb950d1a990ee61dc8041078f324c1338c46878b14849f543b9830e01041c383b9078a0f1c369801706de157c1cd8a030a424fac42d90fd00c61894379865d0cbe4ddc4468790878f1b4c68c43c58da631ca1dcc3b907870c7ca2b43b98786099c6248c1500ba0ee21e1cc9518d20f062af83b98b7e126a1c3cb9704ce2e0a1c1c82119490d0637c8bc0867f2f845db85210abe099219ec86509350cee19d8c5d04ce301a19dc25d04c22fda198c1b906810c362bd878c84571f543eb833d101a08aa180c0a702410beea7a9286811f148404742658f322082020c0411539031e290885a80830bec0208265163a0c040638183160509962cb826503190bee1868b1d04ca2c0c56382fb00810c36020830d0c762b6218cc81510ca229c1d684770e5e5462186c2651606096c563430184ca061217dc53d20850b9e3bf922e84cb4e8c02040b386e609ec6c7835c8083010456c80b3158e096455940b384ca2c0c0208ad91642172440a80b315d20e6ca56426584ca52f458f426581662ba40208ad91642172443287c70b125234542950d03062c5458e8563084502ce0208ad9164217242c480b3158e096c581826528262c7a132c8a710ca4d7c1b78455162a2a142528183163a157c16d859f0e9a1b74288868d26dd02ceaab8b1f00822b640598a852a1a2c542b182651606097c55942659642010456c85c910ca16240c18423163902ce1bd804115b22c842e488a70f8e1fb474f8ea721f6029c08686590dba08941a88ab3056e097c1e08b0280832c84059826505ce2b1c020842515d22b1c1c287830cd6060c8e58b15163a2acca7486650aba067c17d8af7027604a486442fb873614849e690fd27d6216c09186f101a61a1c90281c104a90b9e1328041070a19e42da82e728fe4802132d557158e01041c283c7084902ce5908b1f01662b1c1328041084a2ba40c18b1d0abe0ee20d5c1ab1ece1692132c425083a2c742af833a81672c7c590826515d20dac02082fb160602cc0fc839b074652fc5598815061a0eb217dc44b070d0996020838102be16241e28b0304ca090c57b426586ca3fe43e78388848707e41d191f1260e3b6c05cc7fb038206e2059c10115ed01061988b0300820994563404181662ba40208b1f06622c0c542839b0706473433c9201163a029c2b080b88167010458f8a8506622c0c1218ac701662c5433b946e81670e6c6d3867301660f0c17c87c729322bda121c041163e0dfc1988b03150a0e6c55991cd0cf2480458e80a70ac20c62020ca8506622c0c1b185890736115c56381f906022ba445f87630d0e0bec9058243067e0104a5f881485f70e6c3ea88171e560eb406982fb04a60e8c57b445786621096581826584ca2aca180c3630b120e6c1bd920b156622e43ea88170ec251c41d686f102460be4180912d15ed0cc65428331163e115c5428ae91566061c0888003084a1b74563939d100e19ac3ce86731629115e5428331163e0de41cf83c1077a1e149eb8b1c86630cc4a478ae888ab159c3e388a710463a9a198c331083a))) (q (ReplayFast.packedGroup 6 0x17243ae84971889155e8ff901b27a50f762ff92ae803743141d981f10b2e18e400d85af07ba1acc9c685570aaa4314310819a87bb0eec21c905901fd006e86281f10b22165ca7e87830b5e18ec24b864d0cf6006c3fd86930d661a6421c83dd20b212f411185d1270119366218c13180a31149df85810732229c45a81988c77165c2d78783043118e60f890cb0a07149c21e41f1a18a1e0c0f885030922431404883750b2e0eeca7e85af0d7a435c10c807509fd140e86287830a0518860098375112e4c2403982a721ae4b5c93945038a0607c4a7e81bd8932125c06985970c72180c1e38bcf0a4206f2281c597218a07c404894fd0b5e16441dd82190a06187607e8075014513c62e9920e83e30244862859707761df43c185af03e2124435f86b7043213fc07f927729f2188428885a310d21f0482c8597030e367c89f84e3021a503a10cc05d0fe6168443391e304324efc605816d170d08665fe816d16f107c62cb85af218a1e0c3be800900d6029c0f8849909e2432c1dd85911ae6433c07f81c524fe189410c850e89e316440048ab100ba300c61d8c3d09e242741cc861d0b021a1c83541f1a18a0eec321864d03e2432c31d464da19643143c1805d0776190c3be863b0fe616843938865116a4d9c2e44643a0e203ac7e0463b9fc603ac8414639aa1a061a0d2c4bd0e29022e25b81a50116189e03792148c4b04d43084623975a4efc5cf46218b22123ca7c93991f56141a30ed1e30f921fb49094611830e1536157816f026704cc2a645cd892e126429083c727f634122a9d21b0aa60882112d4a10449140e28181ef0b9907d6212908483bb07740fa8fcd03c2455a2ffd36d27a511b623690da8bf7448c5ff4175879e05d22fac1f906ea49cc90d45f3801220b20bacb33186a30f40ba8c3a8baf05b45c483990bad07169db9319038a4f0495945d7816e1eda043c0871b1117562ea8f8b01e240022eac0eb01ce3e0a2e6c1d71f69172e0b7828c8b931fcc3ae8b8902da30322e3d2d700e6142a06dc21f01b6170e1128611043d16fe0e9949f219d16d62a886d906b515562aa938c8b67157c2ae8cc68b53440c00645a584ee0444a67459b8836103c7e8457d8b264f1a28ec51d03d5154e02792ca8a770f8c21a453380964a0228fc499004d14760b094388a331cfc0fc85d48a130e34a5644f189e23c7a281cfc103b2454a27fc6bf219d13f618d8bf089e701cc91e44f182be15e40628443079912ee18d830b0975139609a81330015136e36e850289770c5c66b44ad8616307224ad40325c6085a23cc6810cde0032123c7110e12091a21dd49d20b210ea0fac1f503b9109607780e72071107685990e9028645da1e7d3e1011a1f348c243c78932125c69e4387a2fa436c0a48fcc8677416489f84da838f53e40e342af81761092126c3a3083906662938198817302e406c424b849a44120f3c597030e06b6080857b05ba01040c1866b0f061e349dc8dc10cca079c07b83c7035a04fc29083cf1fdd079e08082dd0af61e0c9dc86650ce237043c6866b0306010419d8387078e06b40b7813f055e079c1e78521049601fc7f7424b8a42312c117839b049642d40a08fee855f1e0c1bc833b08f2521a0d6c04105ba060c080857b0f1a0f1c3c18dc106f20ceca4381ad073e4ee4332867102be1cf409084d5055e125419281e7049e01041c3852100823e24069910b1f6e312c117944e849f036416181a3049d125615793a1270601b437181a304a111e6a098324879f1e0c29684d128da0b020f3c1e7079d11b60a090a888af40d407390808897068c3634445a8164f7216ec445020206348e6804104d60b72222c041020206348e6846c884b02fc00543838cfe19b4006402ba82e00aa19ecd350df2340216ecbf704d230ba121c243192d05d68af922502e90aae3be93c6802f0aac00b42cb8abe1684911935e84871be463941f583ea5122113c227016202bc5a34227991602b45b5416d8b061e84210410180820084080816d04860ee466641b58d4212ac36383410d9105b6080804102da34cc1358c4882db04046a6802100822f841138d5905ba060c5b780af0aca1e1c0b68c9504ce31220b6c39f03f24c1c24394bf036a0be43e3816d1bfa0cb467b82cb0c7a346216ecccd0487098462442278cfa0082080c04102360404134826b17ed0406010811b044e0404121933685871d0492f4243818a057c2b5858d0946090c30081a3057b1d0429942439e3e02946b780e1020d040608d8021044e0ea40c2853d008209ac0808563187d04061c0815f03f22e0c62581010746090ca5f88a7067904061b281011845005e00b85cc8557005c3c9422782360104113826b180d089e131804082370aac08d82dc832719ec4cc411b844e008408d819309621e1c9d18383001215ac020858d1bd60af416187510cb23bbc9ee84c324a90e0e25887870cf61b1c36586310cf612c42b593dd07ca1922161cb970586325a113c11b00421e1c113853d0706353ca478cef0c7a343c3698bd88707008408d82270082457c3e888b30f0e12ac350922b0d8d0d0632c80070c0a0dd424381f9246e006433486351dd600343a080d8844f089c5ec87872746353c369948f1a1e18f467742278f0e01048af87c70fa2477c45993a3044e12ac1a04227844e159c31e83831d8e) (q (ReplayFast.packedGroup 6 0x68211bc37f0c2d05ae2b0816a81ff0eec07f41d38a9e074a117c15f29b5086611b937e84270da42d241b58f0e06d208dc745023507d61d4827283db0d4430d41dd873a0a9a0edc2e529d9075e1c6843083a715041e841c58616135a0dec123033506c62af81b0836f006c56241b186ca023a0bac58311721f544338d93275651c4795859f0de21a1c09180d3036d00be1b78661005d03ee97a86990e22225c24440dba7d6216c0699366817f2aec56b8adf0b020b2a05bd0cb0a7501e629080378b0203ea00dd0c5003602dc2cb8375073e0ef42be80bf0ba201e406f80e107ba002401b40bf803602dc86285970ba20dd41cf83bd03f21a840c38ef70bb602fc19240b983f206c205bd0c500361df421940a1800e15541ab401ba18a02dc050863d297a006c9f781c5017207542af8521038e036c0de81a4816f148400d90c5297a02849f781d703da4ed425b83750b3e219443388b523c6064c0ec81db07364fac0e980d3073a05d405b40a183ba12dc86283750b2202840488527033612a497a862701461abc35986990d26186486b8435001a22ac1768709247a137a0eec01b218a52f40ee81ed898e5434a8441dd8036431429094bd0efa075c9da859f10ca219c45a91e303261a1c0ec839b279a4fac09180d3116a364c378931e83b72b749df8ace83b32a4c9df8aa083af2a8c59383c115dd07565508b270da62bea0e9d3b50b3e071c433928f23c61be457093bf15f5071e551912315f906f69f5885b01a602da06dc39501b506969fd8a948327216c9d58399152105d61de81c50b224c3c16f850e81b70e6456840b995222b443698ade80bb1d0ca2a40359cd2368c110401b803600d40c990c5006a155c1ba801b073e121c0fc859700ba061c05f8325017243140ed8034817f121c1cf81f906ea19d423d87b5258a068c92981df068240fc36484a9001101e691b869b073e07e41ba805d04de06e419287fb1d2501761618edb0649016678f80c501b500de1ba81f906620e7c1ad80d9006e00642e181a2806f061c05f82af04ae0a041924035806a4d7401b4035803600d42cb805909420754a6340598be600d201bc03500b217ca01ad0c5003600dc31e803500ba386c9ae8489203a071a02ec597030e155c02e8079095211f42124079a18a006c01b863d00ba225c2cb8187061a071401a939f075201e40cd81bc80f33fa48ad81d903e901762cb8187218a006c01b863d038a16442ab8035273e122c2ea8491095205bc02e80790d760b84319848f267a4e6409185110b4601fc4348fbb0f82075c0ab405d80ba14842eb85fb16ed01e60ee821303d900de03c8597030e155c862801b006a4e7c1ba8591034a004c80f830d09521b2401b861d0146527410c807303a60e740ba4219a76e0c9413c41a580f200d418440798012165c0c38557218a006c01a939f06ea164403c8219073a0ef4310822f0349086600980910b2e061c9db8325061a06f410c827983a6527486740798122165c0c390c5003600d49cf837509161754248830d043209e41ce86110c4a0ef403c930f263d09e619281c50b7d08be23e94da83eb008c10294c323860abc03a91a904f2456a0d2c6c90d8e18140d2933c82eb1b2436394050c0a19140d2817503710696384871105b103f60d2850a80c343fc10c403583ea4d742ab81f5218a00d403084810a060e7407e86ad0c8e1fec11e86210e1205d614182f680c300d426681f4806b07d42ab8483003643141ba8597069e07d424080fd0aae164400d90c50d32018415f8175037200d20bac39d0e821c24310933c806b0814a5a86490bde182c01a950104c22ac201ac0051fd2456c8d4862f006901860fa85a9003608bc33c81f5090203f42d485570b22120c34c801b045e06e43a084bd0ab2156c2e686ad064a43141d78897053a15d490a84cb00c205d2117c3250d321644a5a86492606174c117860b223a4824171933c8b53006c9f790c4869f0ef40c3834f29b5133644b819a88f71fec1ba8e930779084e1d78212846f0e8411b41f583ea4f5a170c5910c92182c30390f1223a0c94308862500f20b8499e4331873a0b0a0fac55708f6006c0fa8331091507d62ea92ad03e9122ea6280f701de3e2a23dc4a908f6109600494da83eb109424581f4848f091c17b4331812247fc0cd41b1837e0cc40d8835a84df0e7c1ba9237099a09bc0df8610812b13340df80948aa707e41ba855287bb1a841ee80df246d155e00383d70aab1964920401ba9fa431400d84338b2e17440c380a508660f762c8839f03f20dd425486a1271a48dc00c85550a9e03841ad8331247e0f7436b850e886702941dd80530b220e7c0fc837500120d6c35092370032038419885b51b3e07ac14283dc86630a0c0e0833087bb48fc9f2850e83e31cf40f842d985b216a20f8c5732225006e00d84a903e10d6625b8628845f1814a4a405d8aba08bc5c040378b92086200dc1f1218a0dd42cb801b00ba0f7403693951bc600dc1ac821e87bb006c0f890cb0a4e0f721d9cbdd2246345201bc06d07660eec1ba85d1272a155c6f186210866087c0d78351006d172624b864c80bb006c9ae805c8aaf01b41d985d10c424e546f18f010d5e088a02ec01b218a07c42c88059091249fc343877d0f06432c357805d07ba14442ab850f0fe61bc42cf8865116a) (ReplayFast.packedGroup 6 0x4af20eac86523be160c94388690f364f5c01383770406124424b81d50af61e0c3aa94870dba0be429082418d421cdc31f86c883ab009c1cf886723c6219445a91df003607541709499099252fc120820107761b1c36486050d09080e9eb886523be160c94388671082057c00d855d004e0a74101857b0f064ee432c82cb05b631dc030c0b100c2116a16dc7830af64ee4332867106ee521c39e839f0b0621948ef815f049e0d44163c783073e0b04163869b0e220bdc12881230be10b2e3c1857b2772199416d4203853a21948ef8583250e219c8f1801b0aba0cd418082cb0c7a080a005c1c1037e002a19ac29d27ae0ddc013886523be160c943801b0b2e0c0416583bb066a09ec35085af25c24e84a2542cb9a420b2c63b433590ce478c2ae820384060c2664e826718a10c06171886485bf0eeca4c429da7ae0ddc013886523be160c94388690f36006c14e857b0f064ee43aa94870dba0be416f852115fa2b3439b863d15724df45778641033e2c4c172c52722850b7e3c1857b2772199401382db86ee521c43291df116a0b5e26482c78f06504c16081c106490a76013839f10ce478c43288b523be006c0ea82e1293213249d594bf038206fc34381ff04020eec005c377096e15d4083813302ee002c028861328064c0ca3286c283e307c49da84972271064e34d8192851f2e3c1658bc4846b000405c416b86c608d40b5942b0f8e052c1ef4235a3b20d8c0b581512855080e9af882118d907c62ae8422817f164c15540ab83f2494c1ab85c30002093a030c44103e100b618380aa804f4314016806115ae02fc2ad85b3046a2e9c664852125ee0b8ca808026839715ec11a40bf805a018486280bf2746332205fc581005a0184290859f10ca0b8c5d34061a18a00b405f82030396006c9d1806084071484862802d017e072c016801b04ba2e5497b82e30a3e32020e5c5610ab6542454183790f0608d4a0992291b82148458d8ae70cca1b7454d86d3062e0b0457a87110b224bdc171933d16161ef443288990246055c2d184190e6d02fe86293a3005a072c29090c5005a4f5c1018581274602fc94794770b3e1bc443487c117b6164425b9413176a141428783170a4e048ca948bce8407160401685210b3e21941718a9a817f02fc0e5cb1b0a4251dc5ee40bf817e036c29085810b3e219443391df23c6227c0bac2db02db1b749fd93bf177e072c5da40db8b0214842cf954110ce478c16d93bf0dba072c57340bf8b02006c0db85210b3e21948ef889f1729018612e8c90809f0be439b402f8f061df46a9402d80c2013c24b8491005a1574862802f15ba4d7c9d191e315be05d4548402f80c208140278497092200b42ae90c5005e4e8c17088a71162477c40980bf154500be030804f092e1244016855d005e0e6429080db154102fe2c1839702fe05f42cf80d302460a72030c04f092e12442ae90c500362aec9d18acd0732006c29080db151d01763be8e6a809f017400d802d218a013c9d1852108260b1a027c521005a006c02e875b00c21604862855d0b42219443391e3017e4fd445a8ff310ba32cc5aa8bad1b261bc4027828e817f22d47f98c6118aa4efc1ce8c53063e09ec3478b8a80c302fc56e405d8a42017486293a3003600b42ae85a310ce478c030816d05b24a3c0edc6f1069901862d1886723c6219400d802d0aba43149da82e1251e1bc437c81d500c221741478aa080c32b2c54793bf2a620cd455e405d8a221574016801b218a4e8c2d1886723c60b7c0b682d9251e1bc49eb804f04ba00de01b8b8e809f43141ce837702be4e8c2c8801b096e15d4293805d001208bc224820303ba0b0c1ad850f050215d425b90c506ee006c09a81db05ae002c083817729b2013c02886132912018216fd3d70a22168c43391e3218a4e8c00d802d0aba0b8494786f905be07560ea935f157d0b86593935f15990b7e0af85110b46219c8f18865003615d4293805d001208bc224820303ba0b8c0ec42d997d24d7c5ce42c799aa4d7c631429d8a224aba07dcbe910422eea016c521005a0a742ae80fb0926125c13785810b3e21941718a9881f743143c1829d0e7a15742d18867108203ec9eb830d2396370432c866505820b6411782c708821c4422d81c702da02c45ce42d9a18a1e0c9eb91cb0aba03ec6e086590b46219c420928f0de20b1e39e822f08824e6422d84d5060103ee2d18867108221948628783053a1cf42ae80fb02be15ec18691cb0cb20b1c56f8c63222602c499742c7a18a1e0c8e58659061a15742bd815f0e7a444c22082e308b62a440588b8a81f7168c4338841218a1e0c1bc855d00360b640668dd90ae607c41f79228805b43141bc878301f614442548573096e48a497a8665058e00b40c9c6450d9103ee07d84970952164414e855d276a167c43288b505be064c1718687152212249c680a3251e153c039942685bf157414e80fb092e2a8c1708ade833312a40cc4155862e055207dc4a9218a1e0c79882df0a2215cc25b819b00ba03ec16042df895243143c182de85c722d48ef859127ce51c46c9854f0b610b861cb81bd27990b7e29391bc85b30b6405780b116790b6671e8a7a854f15cc2a5429d8bda4312141d51b0abe4bdc6a9427986c20d9464740e38286038a02cc38100b109be1e3954484af1ae41a041a18726))))) (q (q (q (ReplayFast.packedGroup 6 0x17aa00cd0c5003202ec00593d7035a025400d94130a2a125c2ae857f0b3a21a43e080db18a221745fd40bba7ae002c0d6801b012a02ec3c18dc123961b7432c8515092e15742bf859d10d21f0406d879b10ce21045fd8c1b171202c418b812b02ea116439987372a521bec96340db84ce01fc5ce831d0256055a05dc55d0a2a15fc24b80bb0b39025600d800b27ae157404a81ad0a2a15fc2ae859f10ce478ca0982e0812b2bbc18b8acd001606b428a857f0b3e0a4c4348b270f821e6c3c180db1b8204fc97886dd15721cdc0cf81bc8037002c9eb81ad012a157407d801b024214542ae8b89224630a2090c1a9181a024c5c4401b81f615fc28a859f10d21f0403f801b063a055c0958bc7035209845d7401b825e006a07dc30d0a2a15fc2cf80bb90ce478c43487c10176306c1498c50817701fc18e8157025603ea04ac55d00164f5c0d68515038e02ec593873d012902ee2ae829301762bba04ac57f0a2a167c43291df1546024c7018adf01a6025206dc121021a05d455140bb8a2a2a8c0e3809303522b7a00cd3d7001606b405d857710ca21a43cd80190aba038c28a830d0f06370436e81ad116a0ddc06d948705f252da06dc0db04ce0ae205dc00b0aba06b428a80e3003216042cf81ad0f06370436e88690f362a3437b831d0e6502e62288f808033157400581ad01c6160428a859f10ca22d46c581d5092e0064147886723c60a7200cc00b035a15742c085150b3e219445a8d8b01c607441cf81f900322f1409d829310b22ec43438e8b1b3e09f40ef401983f20e7c43288b506ee057c19888590d0e00640e081b924361fec11080bb017107462ae8581035a14542cf886723c6219445a80e301ca1bdc9a18bad0c46074401941d58aba160400581ad0a2a167c43391e301c6509400581ad0a2a157407181ad0aba16042cf8865116a362c54a855d0b02167c43391e310ca22d40ec934303522a420dec1f31f6106de91b80190aa607041c141758a2a52a20b5d0f307764362072cd8b26862e82071c39b0f55036e9a18b8a81270e5c3d5408f86ca0e3c2c0879f0bd20c6440b88b523c6039410e403786c20d7c6334027871a0f12005c59700160632012c3630ac2160c1c6816b0b3e009407193cc803701fc18381568017006c9eb8377011e002c01380bf092209bc35084892a160384069859123aa00dc2908093290e1b24363864701b60a9c34240db99222c6c1bb863d19e63114a208655033e01fc7d8409397ba1e0c14181bd27d1023e04793d706ee009c0498783054e521a049c08f27ae002c01380bf006e165c06d81750abe024a0bac03700f24bdc2e640db806e06dca8480da811f006c9eb837702be002c2488027073e00dc047873d0f0637048e594870dba183417c824f06a207542cc81f102ea226412041d5a7ae057c1bb8027011e1e0ca43839f0e7a472c6e0860d049e0d442c080370a42167c43282e305b208a2047c00b004e02fc01b8597011e157ca8480938506180a047c58127ae14842cf808f03a901e626c8bbe8017006c01380bf006e002c017cc911636099c622400b805e009c9eb8377290e006c01b80790016024c153c2c50649024e01793d7004e00dc00d80790016024c0f8ca9b058e2e52049c02702be00bc8e5867106ee521c1cf873d049e0d4404981758cca16040f880268017157c2c0839f2272546c432839b297e1b4c8ef88b50ec607fc1008d1309921a1c00540798b0200bc01393d706ee521c01b85a110ca477c45a81752396199415382d700f10a9e0ba802f27ae472c338873d0b021684432802706ee521c0af839f006e093c1a88229054e0b6654d82c784ce2e02153c15f005e472c338802706ee521c1cf873d049e0d4433285810b4207c443242298cca477c2c0801b006e009c1638b9482eb16042d0886523be4f5c00d802f006e009c114817503ab219c8f188650036009c01b863d0d42075445a91df073e52fc26481ff0402002a0f8d1df058d00be00d8027017e00dc1538c91163600bc5ee85210abe160c1d985a327ea219c5b691e303e10a9e2c080370f06009c89c886523be0a9c2af951b250e0b7c68942a7a7ae00dc3c18581227221948ef801b004e08a4047817580f24a1c153408f90ce478c432803700361e0c013808f05be05d2153cd1313fe0cfc63841f1a77e39640e88cf282eb2f6c290817481b7036c58c41d597b64efc5da407980f22efa047c86723c621946478b95277e526418f8c6680c30d841af8abc809f16041c7808e806f00dc2cb818d0b260aac013403783e2165c0c681d510d21e6c43391e327ae006c0138377006e124424b8521284a1a843c186c91b82521c31f86dd009d00de9eb8377004e0754434879b10ce478c420815f0036157416c857b0f064ee46e094870cb21b7417c82db054e00dc0308b9c806f1e0c2bd93b90cb2057c00d855d00c2148401b42a78aba4f5c43388690f36075401391e30f820b643c1857b2772370436e8377290e0be416d86710cb21cf41cf884102be18f412781ff00c2006c2908b8d16ea1cdc1898641021a2e4c09082a701950b6e00d8521151e2a8c0d287370c7a2a349be8a930c82067c1728a9885b3006c2ae82d9284a14842c0829d27f60a3a14ec3c30b02157414e885d0597099c5c3429d973620845c641d58b2e07540c642038746) (q (ReplayFast.packedGroup 6 0x62e30686ee82f7439c8dd84eb234d02fe9a68abe80c7130c1d8405389a20902019c597031a00cc1448025009e165c02981e7030d00ce019804e807f165c0c74033a18a4f5c019851504da06b2019d3d7078600cc2af80630b06167c43391e310ca477c9eb857902be0a2401285971d16047c0ca81ad02761eac701827d0656034c0bd874d0e96196436e8245007e14b426f84e109720f940d181c280c74f5c1e18289004a0e7c3a98063173a2a8c1338b8880c700cc2af85810b3e219c8f18865116a4f5c0d2875b023e3a2c2cb8ff3171e0dbc72c80630dba19641368717035a091437b803f177a14b424c84e108ce46ea019c26527ae0f0c2bc8289004a165c019877d055602fc2a381ad0276145409590ed0a5a0f6c0c5811f17d500ce0af866b006609be0ca81ac84cb19ac12acb9b05962a82124c6f7185107a62c884430a39070e82d8251038607a2120cdcd226508c620091aa83cf07e402c414d829a09520c5c4af0326062c120844a8363438c27791a2834f1bdc11841898de2227207ec53b203d039607e850680bf1fdc7d04025804a431402f8018818f1cfc2ca848c80bf013c28a83730b2e031c1cb812b012614c42af8561135a1bc4072839d04f60c7c02f943326521bac3738249031250745b941899c6e06c2072c515018e0e5c45b91df10ca168c248812b012614c44d686f10abe013c2738597027619ac07280338066069a072c37307421df472a90ed03121dbc29686970a9200fc945818b013a3b6a063c04f0b2e031c072859703630c7c13d946281cb013c2cb80c7009e19ac9d181b10abe544c43288b501ca2e7412e8aa283632e6c12e8aa0832f1bf487940c79c6e061a02fc10d072e15fc2738093025614c417789ad05f21bc4968917924b9009601281e6805f1644a164025804a4f5a005c19500150096136800a804312949ee4019804200945cf8019194a5074132401980422e7c01280190cd632a424d886523be14842af9123193e0174655839b018e4404795402580422e7c6508025169a00641c68583036232a41c28197195650746528021173e00945a6815f00be0062010d0c5009e165c0c3802f2a1a057c137849b10ce478c4328021073a09ec18f868f2746157c1d58c628043057c13785210abe448c33585972746008465a426f8cd6165c9d18cd500435074010402f8b2e00bc0c3866b175a09bca868b8a84df157c290837327462ebc2c093fb0b3e2e84433827b063e478c08f82ac806704ac290803284db057c0ca4265a74632aa0a6c46d029a051c84942559f4a3f340a18f98848b153c2b8845509c509062578298847b1bdc19e422b8a2608aa11bc66b009d00860ca802084671a6422182bd047a062c1f28f048463090c37e8c76845b5434027422b8dee43f2022c04525cd08a60868f1e843b0574094822b02f208c4116937a84371b8439988991136212c8f184f4840f09dc1b38817040e200c14b42078e72205440b878f23c6081a0f9d37d0caa1b0a0efc0851f5107260f881de80eb072403a848883e307c42cd816283e3102420a84171fa907867f1942908063f620efcf351fc1015602a83e881771dd405d41d983c21cd20eac3f30ec1071e28d81c683a34a1c17d955b0faa1c844018212838f1bdc85b9342801f015400741bd8b0e0c1409886fd263a0cb40eb41b78fa63b1a0bac56909bd05b61b8821a82cb07e41cf83750f061e3433c83330a8a11eca404103a8ce52e2050c27b057500560018dc90c1a1e141bc856d0e7a0e7c0fc84870142040c13681830542068c0db8287002a53042fa402b8df200aa0b1d18f236e10447f1413f8e7e1c3c0b2413d82461c3c232412f8246119205dd1cb0ce204f41c2813e811f058c6fe407982ea37f2027c597005e0632019c04f0a62448a00cd0c5003201e4119801a80330064005802f017600cc2af951b2a2e0f546784033aa2621948ef8033011e0a4c96f8cde817735346968bd90a0233ba047c1bd176901e6017951e80672f6c96f8d2e805f4e8c00dc01900664f5c00d855f1aa6002c6a785150a622f74095804f005e3452027c3930dfa26b2017cd4f017633cc1ea802f1a6100ce9eb80330036002c00c81ad0a2a01e4027808f01765074441812f177d023ea0e862d176901e6186941d03e1013ea0e8bca8067006400d855f0a622f6c00580191a9a1454095839b0dee26b200dc00b0032006c6a7951310ca477c019816d1a6100ce01993d700360064017c30d005d006e9eb803300f2006c01993d7011e01e400c800b009e0d84aab8c8a811f01e400c800b003633bc1af804e80f30e1400c800b011e06b4a898865116a038c5e580790f060c7c9a19487174d023e00c800b070a15ec0d6851501c6544c5e58bb510d21e0c3cd834b0ea900ce00c800b0066023c6a7951310ca477c0b6d2df17b9023e01980190016006c0478d4c806700640198d311aa600640b68cf327ae002c00c8d4f2a26219c8f1851517ba0ecc3d5827b063e0cac7ac874a82db002c00c82931a9d00ce9eb8019001606b428a951301c6219c8f18bcb17b61bdc0b68032837b0a4c5ed41a98a4209920bac111062e47b20b1c11123d9045608a8176827f058c34b825482431a8412240fb861a061a06dc07f27f102ee13d811f046e3a2a04ac12f02562a5200cd0c52746006200dc5150dee) (ReplayFast.packedGroup 6 0xf0c02b8318805b162494387d7101a04a41c886f9005a093a125d413064a09920edc18727460d04141803f02ca076c18a423184624e8c14342438da60c52118c6d3069505761c9815d0f1e07dca1a41e183c2114c11884551fb5069e0d38242839f0c5c18e82ee83871b840e1874a8063092c0e78030812715ac2218092815f08140578b3f015a2d82057c0af167d116e8b1916907f63f02082c5250522041490a43ef87025332057c0af01620582145c28b04ba0fba22cc19507550ebe1e383af0782097c15c402d805a0bba22ac45307fe3faa229c1e1046210541fe8fdc8463106420b823083c30784a14841b080a4692227c31b095902861bd80a0888b0aec13d8326879f179c8b640dd89d213ac877408d888a0f3c04680dc84931bf4124444ba2ca45cc2279026888b0f3c222840d07ea3f72222cfd508024622220c31728c110ce2c3802688630c6c37b8425871e54b219bc317066d108e37084128843001c3c280030dc612dc2c5856d27721cf42ac812d0e220a42209c3650cce075c2098816837715b40dd435589b610ba11ec23d04da34d205fc0bf151d0cde2c286f70a36086a0b0d33702c22d0216bc58907363c240be416182c2114c16b42e58a4a0f2a0b0cb2b168e06149d1941d1695056e251856b088a1ea20a8c51b02b5017e0b0805f02a605447c641619f3643540a7908c8077058401d81ea832312c4365403b800e19640af80110076064470f924085671b4c555425984160b82000c35500020aca10ec183043a0ae4172825d05c108760c1821d062609641e0421d8306098410e428b85ca087613383be82cb0984133826f02ca09520edc1db0b120b0a0edc2fd0252072c94382fb0fae1bc43e081db2a52006c37c84b7066e08ea0edc2fb003614440ed41cb87860c6410e82ad066618ac1c881ad03960a0a02bc05705f5087619983c306320874141805708d108761e183190dc20ccc1b587450c56040410e828b0de20a9417d880b082714bc979421d86320bf41b5873904ee0e4c355821d07810fce9ea82a487df0984170401985060c641e082ad0dc200621efc12b05bd0f76304860f0d950466127829d07aa0eca005c00b0231015e005805687a3002c79c43c780163aba1c5c00b07150f16005849e8787002c57c43c180162b6a1dfc00b18bd0ece0058baa8763002c66843af80162c121d5c00b162d0e660058cb086df002c66d436d801634421a7c00b1a110d2e0058d1c8683002c68f433f801634fa19ec00b17a50ce60058bc2866b002c5dc433380162a7a198c00b1a4d0cb60058c6a8633002c5754315801633ea189c00b15910c260058c74860f002c64c430180162e6217cc00b19190bbe0058c1685cb002c60442e180162fe216fc00b17090b6e0058c2485b3002c62642d780162d22165c00b16c90b1e0058a868587002c62742bd8016310215cc00b15690ac60058c38855b002c59142ab80163312153c00b16a50a860058cca853b002c65d429980162f9214bc00b1a890a4e0058be6850f002c6ad428380162c92137c00b19a509560058c9a8477002c6a34237801634e211ac00b161d08b60058cc08457002c642422586da0ce2110c39b0b120b5445c87d51b2605f4097c6f1025d039607286991e0107c63a0874300190726158820b041a403a081c00b19d22f4c68481031a8d071e0058ee682c707240f881c702c610348ca41c7883219420dcc00b18fe30c458241a98c8603bc07b8f8481330e0404c82af043d060635c822482370dac370856328b63b1a076c00b049e33146588cd10ac603b2071c6a10956038424440938b1a1562027c6f707361d92023c38f25b900fe005804680670bfc11d401b9a2e002e9eb803f0066024c0c0800b003600a45c6804f04ce2de2049c59720ba002c0c0801b0126038c049803f0066060400d815f0b2e063411b8195283a33da049c03f0066060467185210016060400d8093007e00cc0c0823719fa157c2c1859f10d21f04027812b01b6306a071c55f01c5013e01f80330302006c0af8aef02362a4a01fc4b5009e00fa071c0e3012500fe862803f001608dc0c0801b0052095201fc181003600fc0af811ba83a09ba049c1ad005f1a84017404f812600fe0c0803f0036057c02781950235013e149803f807e43140c0801b046e002c0148308807f06045848237164d00961c0815f014a1a840fc83a3058648440e082350372088200cc317038d002e012800b03022ebc01f8bad01260062012d3d702be013c012826e8127157c2c081a8804b024c01283990abe08aa049c00b0126013c11690c50cd609745cd402582be002c0c080251776006c01f8be9052609ba049c15f0302006c137800b004a2a4c141800b012608dc5c840938b2e0c340c6400ba7ae00fc0af80930016507400c818105263352049c15f001608b4019803f050e10843ed88bd2a4a0604049855f04ba3272143c03f03020a1c149941d164d002e00581ac807f00fc027428f8d560e9c932422f845e06b2143ca9315da157c049428385262a8213ed2f10fb205da09cc06f027109b637b86fd1a0508ce2528232847b1d6c11e41f18a2207c212bc6ad04ad09961bc930a849f0064653402585120092122c3a3049d09062ba849483cf40dc00241c38c820c547b241a5834a083480b41a5877e44f20c7c6b90879))) (q (ReplayFast.packedGroup 6 0x45140bc833f04761f5c2c981130efa20341f9402b86ba0322013c05b1791005e00b83a91855005e82e853d002e009c1348b12804f005c82e80270a7a3222013d05d0a7a005c82e8bd7004e00ac8e6812f002e33b41c682f51a9100ae82e80170072162c004815f0ade0e0429284b70ab211240e980e3020d009e82e801700722f5c0fc800906f64d04097815f04060324181825f1a920d94013852f06a9005e06d802b051e005a06dc269002d00ae12680170262036c6758bd5023204bc1318cc30056049208cc0db02622f541268ceb0012057c08c8cc323e208c208cc263002d036e126801701b609ac60840db81b604bc1f5811881b70e3c82e83a901b6193a0c8c67b0321036e40a8817116a036a126d341025e0d7c00b8131049a2f542c48263004e330c01280c8849b0e3c9a0812f295a205c8f1824d2a1a534c5e7424d86be075c82e4017826241745888365002e2a640ebc38f295a205445a830f075216241ea8d93049a075a00bcae502622c44473828909ce2a6408c831b002e04ba144c13116220d941d48288826341740988361053e4734561429f826241741b091cd051f09ac5f94131875204c4144c0f305b904c6098905c84bf473482e41198512002c2b7837d02be00241d482dd0b16047c29284b70569040e08c813b0e2e4ec48794097a83a339a02dc05b04be040c14780970b1612dc2928dad0f8e0a7a02dc25f02060a3c150805b16210a8612f8103051e0a84153805b812e088402d42a7990e06d466142a18b12227c3ed88bd0f0e15a4a9282e502010a7e3c280d1030604bc2b28dfd239a319204bd41d0202473404b425f8462040c14f82a115fe097c55742a181aa1d9c37886f705220b7214fc29f196e2b541358c02853f040c147829d0f8e002414f82a1054e337463c8ddd23e10a9e004826b248a3044097815f23e22fca150c2bf15862b940928afe853f040c14e8815053e52e457f429f82060a3c14e8815297231e40818569053a1f1c2d6812f02be0024a0e82dd096e162c2ac8525051207e46cf838106764ea40e9429d8b120e6c8ef88b528e21d84a92824d82461bc423282dc82070a3c3ad822b001608d4144829d066214240818263102a0934116429d846a002c2c494bd052e158c41088a723be22d4795889f2756034c179822c851f0a6414787d528e2048c45c8589073654943b086f108ca01041338c36851f0a6414787c90ce604bc3ed88bd0b120e6ca928761035a1bc4148428f8f9219cc097828f053308d413382b0851f51c409183c9035a08a62c583b4824f03541cb8e6d02f204040948e6b01910496064800923e2057c9a0812e81b70b5496e82dc812f5074641405b830604ba01ccbd7162600e40978d430a3608ec0958c3d01b61ef43df91df0f9238fc701832b01a60f642fb8d3c807308ec01c81831a5500e66a180391a92196c5eb403984762c4c13491cd1911005e1b2838f075a205445a93ab0b12477c73281d7102e478c3e48e9f1d4e43ec3f685f90dbe00e402d8127024a025c37a864b002d036629f91e4813b070404e80d884373fec7fb84eb1ffd02be0578876825f04bc5b382cb150247340b08267166504c62b6878105c904be596812f16be0b2c1148b63043603249a68b6907e2117431b877f0b1e04c4004813b1caa15a4540829920aa178476184830b55086e1148b63025e2d7c165828f16d20fc4378829d16ae161c095851b062e086a14ec12f16be0cbc1654299859603541738b4e851f08a4a0e8b6284530b2c292822884df044c23142318da60322114c2cb0b1604bc5af878713622d841148b69165a08c40b0935f114e0f2c29f8dac84630b2c3c38a81165a08c45a780d5233a1d9c34386f1095623a42e39359298d08c60da82ca845304bc5af83a108c60b2a097ca8104d62cca079c585086103260978cff15e60d3c0648d0b007a1e14686822916b62ef41188c6f0cd6341406686730f8e477c2558ec71e5632b406986a127661b24079825084630d3c06491cd1a1508a60978cff03060d3a064c12f19fe0d3c064818316b503261b8812f19fe2bcc1a782291a0a0f643e387d123be22cc3c38231195a0e7c2ab91fd26be032466c8c6f0cb207e423d4231825e33fc5798bbd1d8e4e8c6864229846232b40978cff069e08a4686877f177a2bcc251829f0faa39b424e8d06846304bc67f82291a1a0b9c1a74229977a1a9c1a7412f8462342c1148d0d177a0d941d4834f0b1222a47ae842503ae04bc683422984522bca118c34f04624734637423184d22bca114c34f04c614f46564207aac60fa208cc11923a6350a08cc6f70dfa3432076c2890462092c08c82a1254e092c14e838b0732523c15383110dc20dac3a282890712143407688170a6a200c10385c104520efa125d3a3046308c413783b3283a057c150824b050f0b8c453424b9042158c0ca82aa8463523c15341cb8396061a0e3c1f9051d00ce37c83950e760bfc13b88b5101200cc3c7875f059a0ecc0fb93c483731e041f6402d805a063202bc1c7037100b601680570f060a6202bc02d00ae0a62109c26705b1015ea09805683b748641094057a97a00b4180802d00ae099c16f40578cd60de41e183ab03960c64163827705fa04441b48565294e5032016c18d0462504c12581db0b121d6c02b94bd005a0e6412e830880af) (q (ReplayFast.packedGroup 6 0x112c811844d2049017621c808d0015010e01f8019831a061c00c8043063e07b400c8043063e061c1be815f03ba047c000405b89f214dc27b4043831a010c3be804300b61a749cf405b80b61bc41e18333072601041e885870616146c15c817d0fae1f04406879b02ae0764168405b80860e841e1876f0b2601041e8813b032d010e14183330da60f0a01cc5850dee146c3b24019831a006401c821d030d00669d18039030e0c640af830d055a00640d680431042158c22c4043857200e41e088a7116a4e8c1418187061a00640d68319055a0dac1998589072e057c0ca81990756002c2b18523038500e60e58187007200941894039840a0c640218783055a1b843be82830396061c18b833306ee50740d682b9033e016ca4c8801114e4e746ef810d0aea0eaca2f827d0071016e1dd80438396061c1ce833306ee4e8ca438283283a06b402d83130aea010a02dc0ab260e4e0c2a640438632010c15686e1030e0ccc0e593a3050650740d683770572521c102819f04fa10a48a8805b229a198410683ab204202f406083b709ca4284a2f90c9028202447d8405b86d6057c32c860d2522091445388af03ee07fc8ef88b50fea13241089383014e00a2021c18706664e8c141839b0b12072c1bb82b9290e0c640af873d0af61e348e58dc106261964306866506ce067c12281f703fe010ca6480d301c205fc01487d5014e05c2027c587009d00e6005809103bd00ae1be81148053041c032402789c6184c84c4015872a0752005c0150016061200ac02b002a009c6e48659007a01740148ae516260e44a0e80c9002f10840204015804e00ac001803d1b921e1402e802900161b8c00a84cf070600e42c585250522485438892fb25da081c1ac4015801604bc00b802b002a097402e8c650cd616b46404015804e00ac01e805d0052002c0978069002a0444676805b19c9005600b8027001604bc0b48225197a00546404039801604bc01c839b00b6339469b8111088101a60158027007a1e1402e8029002e002c09784cf00d200e41cd80ad0222025a056c00b025e08946328441190501a601387851b92196439e858b093a117c00381728057017400b8027001604bc0348369291a044418b8167014e02b41128c8706ea031c661839f03f2486c1eb821f033a085413a8295100e1f0c015858b0209031e00b800b025e01a4a468dfd0aca34ec18b81110052009c1cb94611a821e1c2ef40ad802e002c0978069291a2c42034c05d15ca009c3c3805d001604bc00b8ceb0fda457c67280a7004e15a401480690a4a339c09584a30c02491c261941d19da07ec063813b1ca901a602e800b025e005c675915f19ca37ac013405d80ba18f43c3802680bb00a400b8027001604bc064805d021a3a7c034877f0f0a036a034c00b025e005c02e810d1d3e032401380d1015a01a458887d702d21f0469d85df06863502056c00b025e005c02e810d1d3e034401380ad0a4a2c440b48deb1a7502b6005812f002e01740868e9f01a203240148d4925821f6c45e83930206350202ec02901920e4c02e80ad0072035406881011c8e1f6c45e8103a5ba00e206ac0c9004e1e149a68100815b017401480c90726009c2b48017001604bc5458525096e1bac05680db0ace1fb40b680a70faa04a40bc80270a4a15a42c580c90052022c06a85bb2765036e3698d4881ab1b4c58940af83d2225a056c5250ad212dc26e858b093a485497d84a3040d0176013877f00ba2a2c376821880bb0fc43bf856906e64cb4373827f0daa0aec27195231cd206446e64029804e005c005812f00522f5402e8bd70fda029c1b88a9907b202b45e78b9307e2117431b80af08f21ea2057c3f10ad21b541ab80c680bb1d6c00b800b025e00a45ea948d17660dc4013878715320f645e784b1093a0352014c0270f0a00a40688bb28053009c3c28017001604bc1b48dfd022215940b38bcf099e01745c940178052005c0578bb2802f005c013803d00521f1c45a91df015e33b4a388d930792048c378846519cd02be013841f002f009c3c3801680d32f549178cc3024e2c4200bd3a3015e1f44459800b025e01a487d86dd004e15a401487cb0f82005c5d980db0b161494545808b021a2a645bf831d281e01fc390872b1f9a3fd47f8831f09e24daa06dc02900d2005c5d980d58c7a040a00bc0290f8e477c3e48027001604bc1e48221002e339a034c0691a9102be01383d3007101a601487c919d6005c5ea405d815a2a62015c00b025e350428d815502562f52014c00b025e52440138787001604bc1b487cb100a1f042b4802900061b7418b811105360f2c3358027239a000c005851109aa05642db80af019a401c0f2806880531f1c8ef802927463522014cbd5004e15a43c383c905ca3502013c00b030d005e369802a8017005c0c1800b046a0ac4013802904ce08aa013c235056209841164017802e0cc400580091792110c06a8d2b283a08ba005c05d002e002c06a80271a55035600b826e804f005c02e80271a4501760c1800b802e0cc402e822d073e0cf411b800b01aa158c14c822b03f2526c215823a81ab005c1988297061a0a64115405d846a08dc02e825d0455017600b8331067a08d406a800b072e0c3414b856301b60324089812b067e01740db823a82271f4c0bc40db8016005c19881290c56) (ReplayFast.packedGroup 6 0x9e2558019004e0a2c01384ab008602a404380ec815312ac07d818c810f12ac00c8137010e098416140878956006425280431d8e09843ea82bd05de039416c403181ca0be2013c4ab030e1a842558043095207741cf81cb004a02440e78031038206fc0439401004e1924304860729f2184a013c087039607741bb80250952024425580190086073c01881bf0382020405483bb073e1a841298201280212a425584a50d8615d416080291c16062c9b194f9004d02a600c94871f0a1af40738fc729ce3ea407f8258810f12940ee83770396009425480910956006402181cf0062057c04081370922034c06f847f047e02c4054808729e20b4c17582651f364cf40958100815306fc0e08377073e057c25486bf0c920ef4304860705a6154430940318d4212ac00c80430952020425281370922094406980a903e600c4058c2c305c20af405880f881530eec35e8fc909fe3ecc7df80a91f8d072e2558019094a07741bb80430952020409b809103ce521c35f81cf03963efc7e280ff02ce39a47de41e7895607a20eec4ab031904de255813681db0ec4076824e82d315a429584d309861344974415582aa464a005c00b231a3f440be9184801707740058169234507767ec81631fc100de01b8c7a82871bac0a141d1888a0ca20e3cfcd22ee05cc8b741b19f9a459c0cf917683533fb40b991ac834f069c0ac81731fad069e7ef819f231503c62c58ba309f5019622580f100c906561b1836102c105ee81d91c508a246da05ccfe101723fb20a2c4a5028a06520a3c36f04860cd200ac6f90dc20dac00a412580d216ec0a3812502fa05fc8e441559fd205a48d44145aa063bba092cfdf235246cc2db8155235d03968f194d281930b7c1338300815f032417740a783ca199a02bc057014e129c0c640ad83ce420204dc05901de025e0bd81b109da13a486e405983da016427684ef20f50166235904c80af016402b8125013606a40e3877b0d3a0c9c04b8e39112e02ac05785cb2655015e1d781c700ad026e02c8125038e016434e81d080b3029c193809700b20f1c0568e1b26ba026c16e8717034e41d40779174815b01641e38097064e029c0d480af112e026c16e8717034e45d204dc58d0a52039202cc18d014e01649c480e1012e0c9c056809b015502b604b83271c364e540cd80ac80b306349308185012e0c9c053838100b203bc0578e1b288214ac0cd806d20e60b7438b81dd209501660c2838103f2498404b8327014e0514070944101563f0402c930d214a0a340a7813b0a5245c20f6d07f211213ac82941a7849209ac13640af831a12440d480af014e026e29581a7013601342e2843700d20f841f194dd0c8a1ae496581fd03da504402f41ed8702008c26086e72945069e29583db086d06460b7805e815f124404b80aa814f063404880af014e020404b832701563f040c885b9034e3ef40ac8fbe834f0f7496a4191864e3f0c0b68fbe815f0c9c0c680910b6e025c04081a71f85029e053818c80b3016406280aa814f0c9c0c88125012212c40d480970156029c0c280c10ad614941488069283e4d6c0574191812e02442588191064202ac062818483230244258819103da16e403441ed83221acc2f2419189620644aae86310c920c9c1674145831a06a483880e7204a06140b790a523fe434c0a291710b7210720f4c043064906a619380970351079e83c84eb209d078686593d0837306e40f0908302da41f20f0c10302f241e20dcd08120f605c484341479fde3fc40bc8fde824b14f455240d581aa093a079c06b0031022e31986d1055241a438c403785f200dc648853d024900de56282f90ad207843c08147006e03cc645858b0a4a06e40d3808101163fba0f2c29d1029078613c82f9071e0ea418d83ad102a0a745ca41df8bc607748b584ef22f5077627583ce837312cc0dc41db830600620ecc18302c107569d182c283a714a409341d1a6ba12220e5c2c30da60b6a0dcc5290371070e9e481750c6e0bb20ddd02f206a13ac80540c783ce06940b680c68017104400541b7881e002a0d3c5230015067e206800a833b102c0054199882e002a0cbc517001505fe203800a82fb101400541798806002a0b9c401001505c61ff800a82db0ff4005416987f6002a0b3c3f90015058e1fb800a82b30fd400541558836002a0a5c4190015040e20a800a81bb037408141498622108a092c1252a39051e238804280030d1c00041438376010a098c2dd007a0402097c4090015023e08883930252023c29781d0811f0c5c0ed808f0e4217f2019c52500d1005600a852f0a721d2c01988a681bb037487584ef238d049e25388ab05e104560fc8375073e0d6a081d0e1235613b48d840818102002a02fc05f022902ae0558f7a80bf040c02f412584d2316a08cc31b16010236005827306520244046411580be13140a281491f250436aa6810d028a053c7cf41138c6a0172086d0b1211e05247ca410582c610fc00541038286052c0a38f9681e3114488440db8276053206ac24b07610326133832c815b1c5c06480ac814f1c5c05380c9847a09a40d340c7818e404c1059032818f08241069128817b37f40888856815b40a407a9174815703dc0789024814f45d407b8fca812f0c74227408d88b64f7c7de840122c10216042800a80d310f40f0800a80cb)))) (q (q (ReplayFast.packedGroup 6 0xabc1c0811d0039009e9a2805e801300440138019064612ec004803f00ae01ec7e6917d027645bc24e84b302f9015e008802700320c8c01f838103f214f40c090cf00ae2a341598ab880f74c4c1c38153233100d606b8518801300442db8011007e009c00c838103f212ec19180091e3e16e401a80110b720c8c29480da801300442958011004e006419184bb007e0e040fc856f02be019c03d80c51cba00242d383cd08c206c203dc1f9006b00d40d840678b720042021c5b9029900fe00883810ade038ca2040398a4a0042018c5b7011900be16e813b0e2e077a016d1cd002100a62db8010804f0e8c9cd4023955a2a341ea8aa8803700442dc801a803b07e49399200803700440348491024900660c180118022006200ac1b303de078a008c015031a061c00880c90036084c183401b831a006c013801d06ee005414586a1007e073c01180d301de09443f381bf28823f041dd848a80470634008803f039e0054057828b2746008c13382c30dc20e6c01c8f2b02021f5401791e326be0af2011c18d00224e8c00a82550dc20e6c01c8f2b02021f540178030803700b43a2818d2746006c080802306820a1c00a8309005a4d7c0a2836c804700b43a2818d2746061c00d8101007e051c1b58023003a09dc014812900f61bc403f4015831a4e8c00a818d030e004401f802501aa09840c68015030e004401f802501aa543416f82d905de0af408d82c2802b06349d1802d031a00fc0c381472a1a010c0338015031a00b401f8147030e543403382770de2006c0d6836b003a008c094807b00ff1ef40ab8511069901ee09487450e7200fc0c6823901da0e7c0ae4067831a00b401f814706720db41a085631042229c8ef8ec7088e0e62021c02d00520ce41b683410ac6019c4104029805a063400a82a505f6202c2979140803700fc011818d09ce0f4409d801b0e2e05aa00ac0150525008e18b830b06dd00760c1801d008601fc008810107be0bbc16c833703a9007600e852701010076040801d0116060c03d803f013a00940118013011e10ec014813501310276008818300fe0b6401f82ef01020074045809d05be034c1bb82a301c2037c1618f2b0faa478c05481070266029c0f540a98ab62082053c17701825374a01409d83060a2a047c39d06ee057c0b784b703364bd498482e90e22170c0f8835a803b02040c1801c8117060c040808b003b12a400e408b8306020401f8011011600a4a0884bf04824bd2014c081095200a2045c08109e6066a014c07b01ee043200ec07b01e60d240b7814f01d603dc8224011861a060c0088027019100460af878323960c340c183770af61d54306873d0e8a00b41ce83bd007e087412283510cca004400e81352706091a00ec011003a0c340c1803f0f060ddc3a2802d23960e741de821d02be15ec3aa860d0e7a09140ff8351039e19ac332810700520b040658193013a1c44028808105ee0d64091851105ae032200ec1830e8a00b405d81650585004618681830f061d14016821d0022057c1bb91cb0af61d54306873d0e8a00b41ce83bd048a07fc1a886650cd61b8c01482c10346032c04e86c9021e022c17b4011803a00440904087834a01f401b403d833205b40978fce803f069c0aa4017803e2c0400b93a31635005e54d803d1632005c3698af4802f005c573801f1602076c54180b3153500f600b8ae7003e2c0420f8018803f0ea408c803d003e2a0c54d8363075200640f2942a807b006458d84771636007c541801715ce2a6c57a83050342010401e8143163100f600f8a8306c62a6ca15881705aa006200fc01915360c6c00f8b1b007a2c64047881528560d84043408f803e2c6c54d88b527561a1c2c493330de2477c79580d328e2048ca0e931f008100f654d83a9014e006200fc01715ce00641be856f02be2a6c0548af50c3e2c6432d80410a4a04fa00bc01716022a6c00c803d150602c458d80a915ea0e9400f8b190cb6052409e8040807b11cc00bca9b0032060c5418111011e523c57a8b19007a372458d86590736110400b40a9803202a458c8365017e10cc09840bf81522c641d482bf003213f4094841302921b742178ae68153006400f83a715ae006412d8087a39a2b12027c3170dc2146c00c804f1602158c41088ad0f3607140438732809f0c5c370851b285e2c240278a96810f05443788af116121dec6bb406181520184566877b003101860438ac1063600645478061014e2b2a030ca8f010e2b0418d80470082006414e88152856018416281948153021c5608047008200640548c57063602fc566838f075a205414e8a8e817f006409b849c8153021c054818481630794a5c40a9803215b439e80871582011c020858b02be0e148e58dc10a4a12dc06886e30592156455e8061151e04b406781d71599021e00c80470082021c5658a8f007a2b343698abf0032372432c8420810f011c0208a8f0032021c566877f004e1272043c019030608840b040478032011c5608087157a1e1c31e93a3017e2b32023c0471596196c547404781522af400c837f01622afc30f8acd008e22f43ed92df151d02c60de8a8e81530d7c7ae8a8e810f0c5c28d8087003202a4565803d159a013c54740a9862e146c043801901522b340c183f103120582054c3170a36422c0ec408780321b7437080031595) (q (ReplayFast.packedGroup 6 0x6600680350c8a006201dc48900264e4c000800a80731a6401a803f0d8e02643f24031954a0004016c03f009100a600080351d160ca40d58273039202ac030402380e200d40008010801b00049ae8035012200b4014807100220404a4180a9091249fc05d80b10ca61a6489d8435007e061401c800d023e008c1949059035d003601a843507c20314006809701ba01647918b7d078a00c40fa832902560f3c86f4039806a1224058803f24fe01c401480110202010c027803d23024d1400e402da906024401a806f0272022405f8077016d00a603b92ae800f09c46e6800a800b01340488007005202340024007806a012a002c091006a007c002802f00e250b422192ef0d5a11d40038232800b001401a800300150016000801f0c124b5402f8035007200140d68101008200b41134005832e029400d8004803f00d400cc00100d10056194949d0029005e01a801e800f057c0c280470032001c00b803b00da011496b86a900a500ee00b800708de1ab402e400b886e002a00bc443002d001e2218071090a0064053807d00a200ec96b807300da1fec003805700ce016e359806880af01f403f84d31b3639540a08e32800f0064053807d00a200ec96b806d00e2024c0288019000e01a435980ae807700ec3fd81eb022a04240494053873e0dd4061928d08f20a140f5404fa5ea040409c809a808f0064066809d265500de11181c9006d010e02b8043011d00ce9308032807b00f40dd80ef043500f607380f5015900e601c803d205e05f47bf403d833205b47be4039a06a40c40b98f80803f00fc364401d89721b44059401780e21212001c067003d00060338029000201ec048801e8003019c03d80910052007400b80010005001e261805f0ab202d404f400380f61b2c1ee86c90cb24d8c003806b000608cc1f440038d42004a000c017000200a4268800300f6024430493730bb218c4363936300d600e41f3801304ae1a1201cc0992725005e000801d005200e426880030202134c03d80910a22005c027803d26e618c4363865926c6001c7d2810f2726018caae8046807b144426884d3000200e40018101002e013c014807b0122014c087803d1af6361c0b88d7e807b005c00e8029007213440008003020201ec04886cb007a4d8c33d8063008f011c21682091abd014e7cf8fa302e23e72027c019000602540958615151a2a4c53a8aa1063a159c05e4017800200a401c84d100060404269801900f614440428a77156e2a342b38587025601e4554861502762aac94386fd0da61f5c55c921f0116016c043817302fe4392000c02900f6000419482730122071a000c01709a6130c268804f064e014c000837b056e0d4c049404f802e019426984c309a209ec02782bb29623732027c345068e024a00bc0650072134c268807b1cd202e4194832703a20344050837d05ba005c0488ff11fd205c40274017810a020455b8017008e020c53b40b980f60244063406589a6134403d80910c1219242ec8631017239a403280c78192031a032c329064e034405086850d8d00de0328036818f09cc0e340b987ca01ec06b8648810f3b0c9b5407d805e0082027d1b302963f7a025c04b009e3f7c0b68fe8809f06640be91a8809746f47f78173235d012602f80a4807b0f741f44031960e013c571401b8d7200c4033803d0a66006a002c03100ce012403e8e690172006c0bd8005019605c4067400580fa012c81a91b9000a083c11180d300c1012606380490062019c00b8457007e3a3c04340d3a672115a024c0c7002e00c40338049007a012c06580e9267206e2065d03102e240ea043c1a50195012601f80c7002e00c40338db1010e034c07a804926723ffa063c03100ce002c734803f018d02e66d88e690062019c05c80d5206a00148dc820f0446020403040d5835205cc2289030819f11448d640c7818e032e1118036807b033c065400b801600f400580d51fa605647ed40d78c62026206ac00b02e6067c8c340d381a6073403e801701de115a043c223010d033e06a8103019d035606a816d025e462206ad18f02c64692067c0cb02f206dc8c240cb819646348c381712329032e06591a302ce46da065c159033a46aa008c543002103260b48010818b070c00840c18772004205fc1d3002102ee0f08010816705d400840b1824e0042057c0d9002102a695b80108127024c00840a782b60042052c3cb002102760da801081331794008408f8bba0042046c49d00210136026801081170fc400840038006004203fcdeb002101ee295801080ef14a400840718b1a004202fc5690021015e3bd80108087163c008403f8f0e004201ac4ab002100ce2de8010806316ec008402f8ad6004200ec5a700210026008856f02be07e41c080190012007401794410062349478f83ef055e00cc1d1828106b615440858273002238546ba814f1d7216e4768403380224dd4190813b0b9e06442db81130a560fa2018c02f014a041a017c0110066006400481bf09760c8403b801d0702057c01784d30a5600c2017c2dd005e00d40ef4033802200240388077003206fc19083811a4a010c013401d8022002400c83810ade00746928f1f07de43dc01981bf00ee0c8401385290b6e081c046403380220abc2a684bf26ea03c431a85b7006500760088009003a01dc114401d822e) (ReplayFast.packedGroup 3 0x244a16800b007a4b540148184801b000c350803500d2122407e8090800700d40388031000600bc221867b2a1a0084242800d2842004e01f8184801b1a643599373084e01fa001c001005a00040018035001a01c402d8032800700340188003003200d400b80750002008c021803b0202007c0c28035091201a40098647002a07f408f801d1e4500ee03880351e0212240518135112d007e5be941d18a2196c6194019800600fc0264003800600d400c801700e219249b9860729fe1212001c01700324dcc006803500050066006801e802f00c400680350b9e1a6400c803b002e0004082803d80be0fa402a83ef0309))) (q (ReplayFast.packedGroup 2 0x260098005000e003435c803f0006009400483270276009c895401380260012003c00d000a00fc038803500061a8435c90cb2a1650b400380df01c2061400a800b29ba00a200ac035212a36c4015832904e600da008c071006a004400180150066027401c40158b9e000c3508071006a00fc00686b90c8a) (q (ReplayFast.packedGroup 1 0x260068005006a00240c7801a801300240018005007e004403880350d421a9434490cb090a002c78080df273206149b9800f05da085a006c0c10005) (ReplayFast.packedGroup 0 0x2001401f80030d42001c0048d291bc64e5492983810309)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37959 : (runProg 6 (evenMask 217) (s37959,get4 s37959 0) p37959).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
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
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4477 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4489 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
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
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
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
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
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
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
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
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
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
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h24 h60 h64 h72 h76 h79 h80 h84 h99 h103 h106 h120 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s37959 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3563,(R Z6900 u64 64),(R u1 Z3 1)⟩,⟨(R u93 Z1083 93),Z4478,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1825,(R Z5329 u84 84),Z1825,Z1825⟩,⟨(R u49 Z2531 49),Z6156,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u12 Z159 12),Z3800,Z7145,(R u12 Z159 12)⟩,⟨(R u93 Z1292 93),(R Z4758 u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u103 Z2013 103),Z5464,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2779,Z6394,Z2779,Z2779⟩⟩,⟨⟨(R u65 Z440 65),(R Z4046 u72 72),Z7498,(R u65 Z440 65)⟩,⟨Z1418,(R Z4850 u72 72),Z1418,Z1418⟩,⟨Z2225,Z5657,Z2225,Z2225⟩,⟨Z3015,(R Z6578 u99 99),Z3015,Z3015⟩⟩,⟨⟨Z750,(R Z4274 u84 84),Z7725,Z750⟩,⟨(R u93 Z1534 93),(R (R Z5199 u79 79) u84 84),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2385 45),Z6000,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u120 Z3304 120),Z6724,(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3620,(R Z6958 u64 64),(R u65 Z27 65)⟩,⟨(R Z1143 u88 88),Z4546,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1855,(R Z5354 u84 84),Z1855,Z1855⟩,⟨(R u49 Z2578 49),Z6204,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3864,(R Z7214 u64 64),(R u65 Z232 65)⟩,⟨Z1337,(R (R Z4782 u72 72) u79 79),Z1337,Z1337⟩,⟨(R u103 Z2057 103),Z5510,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u120 (R u103 Z2823 103) 120),Z6432,(R u120 (R u103 Z2823 103) 120),(R u120 (R u103 Z2823 103) 120)⟩⟩,⟨⟨(R Z506 u76 76),Z4155,(R Z7530 u64 64),(R Z506 u76 76)⟩,⟨(R (R Z1460 u76 76) u84 84),(R Z4893 u72 72),(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u60 (R u12 Z2261 12) 60),Z5707,(R u60 (R u12 Z2261 12) 60),(R u60 (R u12 Z2261 12) 60)⟩,⟨(R u60 Z3055 60),Z6608,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z906,Z4322,(R Z7765 u64 64),Z906⟩,⟨(R u93 Z1583 93),(R Z5223 u79 79),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6032,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3341,Z6772,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3672,(R Z7030 u64 64),(R u1 Z44 1)⟩,⟨Z1187,Z4587,Z1187,Z1187⟩,⟨Z1871,(R Z5385 u84 84),Z1871,Z1871⟩,⟨(R u60 Z2648 60),(R Z6260 u99 99),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z291,Z3938,(R Z7311 u99 99),Z291⟩,⟨Z1363,(R Z4802 u72 72),Z1363,Z1363⟩,⟨(R u109 Z2128 109),Z5546,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u120 Z2887 120),Z6516,(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨(R u12 Z567 12),(R Z4198 u79 79),Z7550,(R u12 Z567 12)⟩,⟨(R u93 Z1485 93),Z5091,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2315 109),Z5777,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6648,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z980,Z4370,Z7810,Z980⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5252 u79 79),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2491 49),Z6074,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3434,Z6831,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3741,Z7088,(R u1 Z99 1)⟩,⟨(R u24 Z1207 24),Z4691,(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨Z1956,Z5429,Z1956,Z1956⟩,⟨Z2754,Z6362,Z2754,Z2754⟩⟩,⟨⟨(R u103 Z345 103),(R Z4003 u72 72),(R Z7364 u99 99),(R u103 Z345 103)⟩,⟨Z1395,(R Z4826 u72 72),Z1395,Z1395⟩,⟨(R u106 Z2186 106),Z5602,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u60 Z2959 60),Z6548,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4232 u79 79),(R Z7688 u99 99),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1502 29),Z5148,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2333 45),Z5958,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R Z3234 u64 64),Z6681,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z999,Z4426,Z999,Z999⟩,⟨(R u106 Z1752 106),(R Z5301 u79 79),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2515 113),Z6114,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3489,Z6856,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3572,Z6918,(R u1 Z8 1)⟩,⟨(R u24 Z1107 24),Z4506,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1829,(R Z5335 u84 84),Z1829,Z1829⟩,⟨(R u113 Z2551 113),(R Z6168 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3816,Z7156,(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1307,(R Z4766 u72 72),Z1307,Z1307⟩,⟨(R u103 (R Z2026 u99 99) 103),Z5472,(R u103 (R Z2026 u99 99) 103),(R u103 (R Z2026 u99 99) 103)⟩,⟨(R Z2809 u56 56),Z6408,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4124 u79 79),(R Z7513 u99 99),(R u65 Z452 65)⟩,⟨(R u60 Z1422 60),(R Z4858 u72 72),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2238,Z5667,Z2238,Z2238⟩,⟨Z3041,(R Z6586 u99 99),Z3041,Z3041⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u79 79) 80),(R Z4292 u84 84),(R Z7735 u99 99),(R u80 (R (R Z826 u76 76) u79 79) 80)⟩,⟨(R u29 Z1554 29),(R (R Z5207 u79 79) u84 84),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2398 45),Z6008,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R Z3313 u124 124),Z6741,(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3639,Z6990,(R u65 Z31 65)⟩,⟨Z1148,Z4552,Z1148,Z1148⟩,⟨Z1859,(R Z5362 u84 84),Z1859,Z1859⟩,⟨(R u49 Z2588 49),Z6214,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z249,Z3874,(R Z7247 u64 64),Z249⟩,⟨Z1345,(R (R Z4786 u72 72) u84 84),Z1345,Z1345⟩,⟨(R u120 (R u103 Z2062 103) 120),Z5519,(R u120 (R u103 Z2062 103) 120),(R u120 (R u103 Z2062 103) 120)⟩,⟨(R u103 Z2832 103),Z6440,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u12 Z518 12),Z4172,(R Z7534 u99 99),(R u12 Z518 12)⟩,⟨(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R Z5057 u79 79) u84 84),(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R (R Z1465 u76 76) u84 84) u124 124)⟩,⟨Z2273,Z5715,Z2273,Z2273⟩,⟨(R u60 Z3062 60),Z6616,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z927,Z4328,(R (R Z7775 u64 64) u99 99),Z927⟩,⟨Z1606,(R Z5229 u79 79),Z1606,Z1606⟩,⟨(R u80 Z2470 80),Z6046,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3357,Z6795,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3691,Z7055,(R u65 Z64 65)⟩,⟨Z1193,Z4603,Z1193,Z1193⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5406 u84 84),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R (R Z2678 u84 84) u124 124),Z6272,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R Z295 u72 72),(R (R Z3982 u72 72) u79 79),(R Z7319 u64 64),(R Z295 u72 72)⟩,⟨Z1380,(R Z4808 u72 72),Z1380,Z1380⟩,⟨(R u106 Z2171 106),Z5558,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u120 (R Z2891 u88 88) 120),Z6524,(R u120 (R Z2891 u88 88) 120),(R u120 (R Z2891 u88 88) 120)⟩⟩,⟨⟨(R u12 Z574 12),(R Z4203 u79 79),(R Z7556 u64 64),(R u12 Z574 12)⟩,⟨(R u93 Z1489 93),Z5097,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2319 109),Z5788,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3180 u64 64),Z6656,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z985 u84 84),Z4379,(R Z7822 u64 64),(R Z985 u84 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5258 u79 79),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2495 49),Z6082,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3452,Z6835,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3760,Z7093,(R u1 Z103 1)⟩,⟨(R u24 Z1215 24),Z4704,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z1966,Z5437,Z1966,Z1966⟩,⟨(R u120 Z2764 120),Z6370,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z357,(R Z4010 u72 72),(R Z7376 u64 64),Z357⟩,⟨Z1402,(R Z4832 u72 72),Z1402,Z1402⟩,⟨Z2197,Z5612,Z2197,Z2197⟩,⟨(R u106 Z2989 106),Z6556,(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨(R Z693 u16 16),(R Z4247 u79 79),(R Z7697 u99 99),(R Z693 u16 16)⟩,⟨(R u29 Z1506 29),Z5156,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 (R u106 Z2356 106) 109),Z5968,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨Z3243,(R Z6688 u64 64),Z3243,Z3243⟩⟩,⟨⟨Z1003,Z4436,Z1003,Z1003⟩,⟨Z1761,(R Z5312 u79 79),Z1761,Z1761⟩,⟨(R u113 Z2519 113),Z6126,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3498,(R Z6862 u64 64),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3591,Z6949,(R u65 Z19 65)⟩,⟨Z1120,Z4512,Z1120,Z1120⟩,⟨Z1833,(R Z5342 u84 84),Z1833,Z1833⟩,⟨(R u113 Z2555 113),Z6182,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z3824,Z7181,(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1323,(R (R Z4770 u72 72) u79 79),Z1323,Z1323⟩,⟨Z2030,Z5480,Z2030,Z2030⟩,⟨(R u120 Z2815 120),(R Z6416 u99 99),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R u12 Z471 12),Z4132,(R Z7521 u64 64),(R u12 Z471 12)⟩,⟨(R u60 Z1426 60),(R Z4866 u72 72),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2242,Z5675,Z2242,Z2242⟩,⟨Z3045,(R Z6594 u99 99),Z3045,Z3045⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4306 u84 84),Z7746,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1564 29),(R Z5211 u79 79),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6016,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3320,Z6751,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3645,(R Z7002 u99 99),(R u1 Z36 1)⟩,⟨(R u24 Z1154 24),Z4566,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1863,(R Z5368 u84 84),Z1863,Z1863⟩,⟨(R u113 Z2602 113),Z6228,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z263,Z3878,Z7265,Z263⟩,⟨Z1353,(R (R Z4790 u72 72) u84 84),Z1353,Z1353⟩,⟨(R u120 Z2070 120),Z5527,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u120 Z2869 120),Z6496,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z531,Z4187,Z7540,Z531⟩,⟨(R u29 Z1472 29),(R Z5076 u84 84),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2298 45),Z5724,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u60 Z3072 60),(R Z6626 u64 64),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R Z933 u84 84),Z4336,(R Z7785 u99 99),(R Z933 u84 84)⟩,⟨Z1639,(R Z5235 u79 79),Z1639,Z1639⟩,⟨(R u80 Z2476 80),Z6058,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3375,(R Z6805 u64 64),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3721,Z7061,(R u65 Z68 65)⟩,⟨(R Z1197 u88 88),Z4616,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1940,(R Z5417 u84 84),Z1940,Z1940⟩,⟨(R u113 Z2714 113),Z6286,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z299 u72 72),(R Z3990 u72 72),(R Z7344 u99 99),(R Z299 u72 72)⟩,⟨Z1384,(R Z4814 u72 72),Z1384,Z1384⟩,⟨(R u106 Z2176 106),Z5579,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u113 Z2921 113),(R Z6532 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u12 Z581 12),(R Z4211 u79 79),(R Z7565 u64 64),(R u12 Z581 12)⟩,⟨(R u93 Z1493 93),Z5109,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2323 109),Z5809,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3195,Z6664,Z3195,Z3195⟩⟩,⟨⟨Z991,Z4402,Z7846,Z991⟩,⟨(R Z1733 u42 42),(R Z5271 u79 79),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2507 113),Z6090,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3458,Z6840,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3764,Z7120,(R u65 Z117 65)⟩,⟨(R (R u24 Z1226 24) u56 56),Z4731,(R (R u24 Z1226 24) u56 56),(R (R u24 Z1226 24) u56 56)⟩,⟨Z1971,Z5445,Z1971,Z1971⟩,⟨(R u120 Z2771 120),Z6378,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R u24 Z365 24),(R Z4027 u72 72),Z7390,(R u24 Z365 24)⟩,⟨Z1407,(R Z4838 u72 72),Z1407,Z1407⟩,⟨Z2210,Z5623,Z2210,Z2210⟩,⟨Z2999,Z6564,Z2999,Z2999⟩⟩,⟨⟨(R u80 Z710 80),(R Z4252 u79 79),Z7705,(R u80 Z710 80)⟩,⟨(R u29 Z1510 29),Z5182,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 (R u106 Z2360 106) 109),Z5980,(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨Z3261,(R Z6700 u64 64),Z3261,Z3261⟩⟩,⟨⟨(R u24 Z1007 24),Z4450,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R Z1791 u39 39),(R Z5316 u84 84),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2523 49),(R Z6136 u99 99),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3506,(R Z6873 u64 64),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3616,Z6953,(R u65 Z23 65)⟩,⟨Z1138,Z4520,Z1138,Z1138⟩,⟨Z1837,(R Z5350 u84 84),Z1837,Z1837⟩,⟨Z2574,Z6196,Z2574,Z2574⟩⟩,⟨⟨(R u1 Z206 1),Z3858,(R Z7206 u99 99),(R u1 Z206 1)⟩,⟨Z1330,(R (R Z4774 u72 72) u79 79),Z1330,Z1330⟩,⟨Z2048,Z5501,Z2048,Z2048⟩,⟨(R u120 (R u103 Z2819 103) 120),Z6424,(R u120 (R u103 Z2819 103) 120),(R u120 (R u103 Z2819 103) 120)⟩⟩,⟨⟨(R u106 Z495 106),Z4146,Z7525,(R u106 Z495 106)⟩,⟨(R u60 Z1431 60),(R Z4874 u72 72),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u12 Z2251 12),Z5696,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R Z3049 u124 124),Z6601,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4314,(R Z7753 u64 64),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1568 29),(R Z5217 u79 79),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2446,Z6024,Z2446,Z2446⟩,⟨Z3331,(R Z6763 u64 64),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3653,(R Z7015 u64 64),(R u1 Z40 1)⟩,⟨Z1160,Z4572,Z1160,Z1160⟩,⟨(R Z1867 u99 99),(R Z5377 u84 84),(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨(R u113 Z2614 113),Z6242,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z270,Z3882,(R Z7291 u64 64),Z270⟩,⟨Z1357,(R (R Z4798 u72 72) u84 84),Z1357,Z1357⟩,⟨(R u109 (R u106 Z2115 106) 109),Z5536,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨(R u120 Z2877 120),Z6508,(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),(R (R Z4192 u79 79) u84 84),Z7544,(R (R Z560 u76 76) u79 79)⟩,⟨(R u29 Z1477 29),(R Z5086 u84 84),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2305 45),Z5756,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6634,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z959,Z4362,Z7798,Z959⟩,⟨(R u80 Z1648 80),(R Z5242 u79 79),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u80 Z2480 80),(R Z6066 u99 99),(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3395,Z6812,Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z88,Z3735,Z7084,Z88⟩,⟨(R u24 Z1202 24),Z4675,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z1947,Z5421,Z1947,Z1947⟩,⟨Z2734,Z6350,Z2734,Z2734⟩⟩,⟨⟨(R Z323 u39 39),(R Z3996 u72 72),Z7351,(R Z323 u39 39)⟩,⟨Z1390,(R Z4820 u72 72),Z1390,Z1390⟩,⟨(R u106 Z2182 106),Z5588,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u113 Z2939 113),Z6540,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),(R Z4218 u79 79),(R Z7596 u64 64),(R (R u12 Z591 12) u16 16)⟩,⟨(R u93 Z1497 93),Z5121,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2328 109),Z5862,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3209,Z6674,Z3209,Z3209⟩⟩,⟨⟨(R u24 Z995 24),Z4416,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R Z1737 u42 42),(R Z5279 u79 79),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2511 113),(R Z6098 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3464,(R Z6848 u99 99),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3793,(R Z7137 u99 99),(R Z139 u99 99)⟩,⟨Z1278,(R Z4753 u72 72),Z1278,Z1278⟩,⟨Z1976,Z5454,Z1976,Z1976⟩,⟨(R u120 Z2775 120),Z6386,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R Z375 u16 16),(R Z4032 u72 72),(R Z7492 u99 99),(R Z375 u16 16)⟩,⟨Z1413,(R Z4844 u72 72),Z1413,Z1413⟩,⟨Z2214,Z5642,Z2214,Z2214⟩,⟨(R u60 Z3006 60),(R Z6572 u99 99),(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨(R Z745 u16 16),(R Z4262 u84 84),Z7712,(R Z745 u16 16)⟩,⟨(R u93 Z1530 93),(R (R Z5195 u79 79) u84 84),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2364 109),Z5992,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3294,Z6713,Z3294,Z3294⟩⟩,⟨⟨(R u93 Z1070 93),Z4467,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1821,(R Z5322 u84 84),Z1821,Z1821⟩,⟨(R u49 Z2527 49),Z6146,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3546,Z6887,Z3546,Z3546⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3564,Z6903,(R u1 Z4 1)⟩,⟨Z1091,Z4489,Z1091,Z1091⟩,⟨Z1826,(R Z5330 u84 84),Z1826,Z1826⟩,⟨(R u49 Z2532 49),Z6158,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z160,Z3810,Z7146,Z160⟩,⟨(R u93 Z1293 93),(R Z4759 u72 72),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u103 Z2019 103),Z5467,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2780,Z6396,Z2780,Z2780⟩⟩,⟨⟨(R u65 Z441 65),(R Z4047 u72 72),Z7499,(R u65 Z441 65)⟩,⟨(R u12 Z1419 12),(R Z4853 u72 72),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨Z2234,Z5662,Z2234,Z2234⟩,⟨Z3018,(R Z6580 u99 99),Z3018,Z3018⟩⟩,⟨⟨(R u80 Z819 80),(R Z4276 u84 84),(R Z7731 u64 64),(R u80 Z819 80)⟩,⟨(R u93 Z1535 93),(R (R Z5202 u79 79) u84 84),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2386 45),Z6002,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u120 Z3305 120),(R Z6730 u64 64),(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3632,Z6982,(R u65 Z28 65)⟩,⟨(R Z1144 u88 88),Z4547,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1856,(R Z5357 u84 84),Z1856,Z1856⟩,⟨(R u49 Z2579 49),Z6208,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3866,Z7224,(R u65 Z233 65)⟩,⟨Z1341,(R (R Z4783 u72 72) u79 79),Z1341,Z1341⟩,⟨(R u103 Z2058 103),Z5511,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u103 Z2827 103),Z6434,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z512,Z4156,(R Z7531 u99 99),Z512⟩,⟨(R (R Z1462 u76 76) u124 124),(R Z4896 u72 72),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u60 (R u12 Z2262 12) 60),Z5708,(R u60 (R u12 Z2262 12) 60),(R u60 (R u12 Z2262 12) 60)⟩,⟨(R u60 Z3056 60),Z6610,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z907,Z4324,(R Z7769 u99 99),Z907⟩,⟨(R u93 Z1590 93),(R Z5224 u79 79),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6034,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3351,Z6773,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3675,Z7039,(R u1 Z45 1)⟩,⟨Z1190,Z4588,Z1190,Z1190⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z5388 u84 84),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R Z2651 u56 56),Z6264,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z292,(R Z3978 u72 72),Z7312,Z292⟩,⟨Z1368,(R Z4803 u72 72),Z1368,Z1368⟩,⟨(R u106 Z2164 106),Z5549,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u120 (R Z2888 u88 88) 120),Z6518,(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨(R u12 Z568 12),(R Z4199 u79 79),(R Z7551 u64 64),(R u12 Z568 12)⟩,⟨(R u93 Z1486 93),Z5092,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2316 109),Z5778,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6650 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z981,Z4372,(R Z7814 u64 64),Z981⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5253 u79 79),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2492 49),Z6076,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3437,Z6832,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3756,Z7089,(R u1 Z100 1)⟩,⟨(R u24 Z1209 24),Z4692,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z1957,Z5430,Z1957,Z1957⟩,⟨(R Z2757 u56 56),Z6364,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),(R Z4006 u72 72),Z7370,(R (R Z347 u72 72) u79 79)⟩,⟨Z1396,(R Z4827 u72 72),Z1396,Z1396⟩,⟨(R u106 Z2187 106),Z5607,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u106 Z2978 106),Z6550,(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4234 u79 79),Z7689,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1503 29),Z5151,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2337 45),Z5962,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3235 u64 64),Z6682,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u24 Z1000 24),Z4427,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u106 Z1753 106),(R Z5302 u79 79),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2516 113),Z6116,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3491,Z6857,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3574,Z6924,(R u1 Z12 1)⟩,⟨(R u24 Z1108 24),Z4507,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1830,(R Z5338 u84 84),Z1830,Z1830⟩,⟨(R u113 Z2552 113),Z6170,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3818,Z7165,(R (R Z189 u72 72) u76 76)⟩,⟨Z1309,(R Z4767 u72 72),Z1309,Z1309⟩,⟨(R u103 Z2027 103),Z5475,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R (R Z2810 u39 39) u56 56),Z6410,(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨Z455,(R Z4126 u84 84),Z7514,Z455⟩,⟨(R u60 (R u12 Z1423 12) 60),(R Z4859 u72 72),(R u60 (R u12 Z1423 12) 60),(R u60 (R u12 Z1423 12) 60)⟩,⟨(R Z2239 u99 99),Z5670,(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨Z3042,(R Z6588 u99 99),Z3042,Z3042⟩⟩,⟨⟨(R u80 (R (R Z827 u72 72) u79 79) 80),(R Z4294 u84 84),(R (R Z7740 u64 64) u99 99),(R u80 (R (R Z827 u72 72) u79 79) 80)⟩,⟨(R u29 Z1555 29),(R Z5208 u79 79),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2409 109),Z6010,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3317,(R Z6747 u64 64),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3641,Z6994,(R u65 Z32 65)⟩,⟨(R u24 Z1149 24),Z4553,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z1860,(R Z5363 u84 84),Z1860,Z1860⟩,⟨(R u49 Z2589 49),Z6216,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z256,Z3875,(R Z7248 u99 99),Z256⟩,⟨Z1347,(R (R Z4787 u72 72) u84 84),Z1347,Z1347⟩,⟨(R u120 (R u103 Z2064 103) 120),Z5520,(R u120 (R u103 Z2064 103) 120),(R u120 (R u103 Z2064 103) 120)⟩,⟨(R u103 Z2833 103),Z6444,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u12 Z519 12),Z4182,(R Z7536 u99 99),(R u12 Z519 12)⟩,⟨(R u29 Z1468 29),(R Z5058 u79 79),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u106 Z2279 106),Z5716,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R u60 Z3066 60),Z6618,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R Z930 u84 84),Z4332,(R Z7776 u99 99),(R Z930 u84 84)⟩,⟨(R u24 Z1611 24),(R Z5230 u79 79),(R u24 Z1611 24),(R u24 Z1611 24)⟩,⟨(R u80 Z2471 80),Z6048,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3359,Z6798,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3716,Z7057,(R u65 Z65 65)⟩,⟨Z1194,Z4604,Z1194,Z1194⟩,⟨Z1924,(R Z5407 u84 84),Z1924,Z1924⟩,⟨(R u49 Z2682 49),Z6274,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z296 u72 72),(R (R Z3983 u72 72) u79 79),Z7321,(R Z296 u72 72)⟩,⟨Z1381,(R Z4811 u72 72),Z1381,Z1381⟩,⟨(R u106 Z2173 106),Z5572,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u120 (R Z2892 u88 88) 120),Z6526,(R u120 (R Z2892 u88 88) 120),(R u120 (R Z2892 u88 88) 120)⟩⟩,⟨⟨(R u12 Z575 12),(R Z4204 u79 79),Z7559,(R u12 Z575 12)⟩,⟨(R u93 Z1490 93),Z5101,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2320 109),Z5802,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3181 u64 64),Z6658,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R Z986 u84 84),Z4380,Z7825,(R Z986 u84 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5259 u79 79),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2498 49),Z6084,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3454,Z6837,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3761,(R Z7094 u64 64),(R u1 Z104 1)⟩,⟨(R u24 Z1218 24),Z4706,(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨Z1967,Z5438,Z1967,Z1967⟩,⟨Z2768,Z6372,Z2768,Z2768⟩⟩,⟨⟨(R u24 Z359 24),(R Z4012 u72 72),Z7377,(R u24 Z359 24)⟩,⟨Z1403,(R Z4833 u72 72),Z1403,Z1403⟩,⟨Z2198,Z5615,Z2198,Z2198⟩,⟨(R u106 Z2991 106),Z6558,(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨(R Z694 u16 16),(R Z4248 u79 79),(R Z7698 u99 99),(R Z694 u16 16)⟩,⟨(R u29 Z1507 29),Z5159,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2357 109),Z5974,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3258,Z6690,Z3258,Z3258⟩⟩,⟨⟨Z1004,Z4446,Z1004,Z1004⟩,⟨(R Z1787 u39 39),(R Z5313 u84 84),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2520 113),Z6130,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3500,Z6863,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3613,(R Z6950 u99 99),(R u65 Z20 65)⟩,⟨Z1127,Z4515,Z1127,Z1127⟩,⟨Z1834,(R Z5343 u84 84),Z1834,Z1834⟩,⟨(R u113 Z2556 113),Z6184,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z3825,(R Z7187 u64 64),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1327,(R (R Z4771 u72 72) u79 79),Z1327,Z1327⟩,⟨Z2041,Z5494,Z2041,Z2041⟩,⟨(R u120 (R u103 Z2816 103) 120),Z6418,(R u120 (R u103 Z2816 103) 120),(R u120 (R u103 Z2816 103) 120)⟩⟩,⟨⟨(R Z484 u42 42),Z4136,(R Z7522 u99 99),(R Z484 u42 42)⟩,⟨(R u12 Z1427 12),(R Z4867 u72 72),(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u60 Z2248 60),Z5678,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R Z3046 u124 124),(R Z6596 u99 99),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4308 u84 84),(R Z7747 u64 64),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1565 29),(R Z5212 u79 79),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2420 109),Z6018,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3325,Z6753,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3649,(R Z7004 u99 99),(R u1 Z37 1)⟩,⟨(R u24 Z1155 24),Z4567,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1864,(R Z5372 u84 84),Z1864,Z1864⟩,⟨(R u113 Z2603 113),(R Z6230 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z267,Z3879,(R Z7271 u64 64),Z267⟩,⟨Z1354,(R (R Z4793 u72 72) u84 84),Z1354,Z1354⟩,⟨(R u120 Z2073 120),Z5530,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u120 Z2871 120),(R Z6498 u99 99),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨Z554,Z4188,Z7541,Z554⟩,⟨(R u29 Z1473 29),(R Z5078 u84 84),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2299 45),Z5741,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z6628 u64 64),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z934,Z4347,(R (R Z7786 u64 64) u99 99),Z934⟩,⟨(R u80 Z1642 80),(R Z5237 u79 79),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u80 Z2477 80),Z6060,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3382,Z6807,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3722,Z7066,(R u65 Z69 65)⟩,⟨(R Z1198 u88 88),Z4618,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1943,Z5418,Z1943,Z1943⟩,⟨(R u113 Z2719 113),Z6288,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z300,(R Z3991 u72 72),Z7345,Z300⟩,⟨Z1385,(R Z4815 u72 72),Z1385,Z1385⟩,⟨(R u106 Z2177 106),Z5580,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u113 Z2928 113),(R Z6534 u99 99),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u12 Z585 12),(R Z4212 u79 79),Z7580,(R u12 Z585 12)⟩,⟨(R u93 Z1494 93),Z5110,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2324 109),Z5816,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3206,Z6666,Z3206,Z3206⟩⟩,⟨⟨Z992,Z4404,(R Z7848 u64 64),Z992⟩,⟨(R Z1734 u42 42),(R Z5272 u79 79),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2508 113),Z6092,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3460,Z6841,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3765,Z7121,(R u65 Z125 65)⟩,⟨(R (R u24 Z1227 24) u56 56),Z4732,(R (R u24 Z1227 24) u56 56),(R (R u24 Z1227 24) u56 56)⟩,⟨Z1972,Z5448,Z1972,Z1972⟩,⟨(R u120 Z2772 120),Z6380,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z366,(R Z4028 u72 72),(R Z7397 u64 64),Z366⟩,⟨Z1408,(R Z4839 u72 72),Z1408,Z1408⟩,⟨Z2211,Z5624,Z2211,Z2211⟩,⟨(R u60 Z3000 60),(R Z6566 u64 64),(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩,⟨⟨(R u80 Z711 80),(R Z4254 u84 84),Z7707,(R u80 Z711 80)⟩,⟨(R u93 Z1527 93),Z5192,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 (R u106 Z2361 106) 109),Z5986,(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨Z3263,(R Z6706 u64 64),Z3263,Z3263⟩⟩,⟨⟨(R u24 Z1008 24),Z4451,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1818,(R Z5317 u84 84),Z1818,Z1818⟩,⟨(R u49 Z2524 49),Z6138,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3528,Z6876,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3617,Z6955,(R u65 Z24 65)⟩,⟨Z1139,Z4531,Z1139,Z1139⟩,⟨Z1838,(R Z5351 u84 84),Z1838,Z1838⟩,⟨Z2575,(R Z6198 u99 99),Z2575,Z2575⟩⟩,⟨⟨(R u65 Z221 65),Z3859,Z7207,(R u65 Z221 65)⟩,⟨Z1333,(R (R Z4775 u72 72) u79 79),Z1333,Z1333⟩,⟨(R Z2052 u39 39),Z5502,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u120 Z2820 120),Z6426,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z502,Z4147,Z7527,Z502⟩,⟨(R u60 (R u12 Z1432 12) 60),(R Z4875 u72 72),(R u60 (R u12 Z1432 12) 60),(R u60 (R u12 Z1432 12) 60)⟩,⟨(R u60 (R u12 Z2252 12) 60),Z5697,(R u60 (R u12 Z2252 12) 60),(R u60 (R u12 Z2252 12) 60)⟩,⟨(R Z3050 u124 124),Z6602,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4316,(R Z7758 u64 64),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1569 29),(R Z5220 u79 79),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R Z2456 u64 64),(R Z6026 u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3333,Z6768,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3654,Z7016,(R u1 Z41 1)⟩,⟨Z1161,Z4583,Z1161,Z1161⟩,⟨(R Z1868 u99 99),(R Z5380 u84 84),(R Z1868 u99 99),(R Z1868 u99 99)⟩,⟨(R u113 Z2616 113),Z6252,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z281,Z3883,Z7307,Z281⟩,⟨Z1358,(R Z4799 u72 72),Z1358,Z1358⟩,⟨(R u109 (R u106 Z2116 106) 109),Z5537,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R u120 Z2878 120),Z6510,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),(R Z4194 u79 79),(R Z7545 u64 64),(R (R Z561 u76 76) u79 79)⟩,⟨(R u29 Z1478 29),(R Z5087 u84 84),(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u45 Z2312 45),Z5759,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6636,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z960,Z4364,Z7801,Z960⟩,⟨(R u80 Z1651 80),(R Z5246 u79 79),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u80 Z2481 80),(R Z6068 u99 99),(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3412,(R Z6817 u64 64),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3737,Z7085,(R u1 Z89 1)⟩,⟨(R u24 Z1203 24),Z4686,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z1948,Z5422,Z1948,Z1948⟩,⟨Z2742,Z6352,Z2742,Z2742⟩⟩,⟨⟨(R Z324 u39 39),(R Z3998 u72 72),(R Z7352 u64 64),(R Z324 u39 39)⟩,⟨Z1391,(R Z4821 u72 72),Z1391,Z1391⟩,⟨(R u106 Z2183 106),Z5593,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨Z2942,Z6542,Z2942,Z2942⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4219 u79 79),(R Z7611 u64 64),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1499 93),Z5128,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2329,Z5868,Z2329,Z2329⟩,⟨Z3211,Z6676,Z3211,Z3211⟩⟩,⟨⟨(R u24 Z996 24),Z4418,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R u106 Z1749 106),(R Z5283 u79 79),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u113 Z2512 113),(R Z6100 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3465,(R Z6849 u99 99),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z141,Z3794,(R Z7138 u99 99),Z141⟩,⟨(R u93 Z1281 93),(R Z4754 u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u103 Z2006 103),Z5455,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R u120 Z2776 120),Z6388,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z406,(R Z4042 u72 72),Z7493,Z406⟩,⟨Z1414,(R Z4847 u72 72),Z1414,Z1414⟩,⟨Z2219,Z5646,Z2219,Z2219⟩,⟨(R u60 Z3007 60),(R Z6574 u99 99),(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4266 u84 84),Z7716,(R Z746 u16 16)⟩,⟨(R u93 Z1531 93),(R (R Z5196 u79 79) u84 84),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2365 109),(R Z5994 u99 99),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R u120 Z3298 120),Z6720,(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩,⟨⟨(R u93 Z1076 93),Z4468,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1822,(R Z5326 u84 84),Z1822,Z1822⟩,⟨(R u49 Z2528 49),Z6148,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3547,(R Z6892 u99 99),Z3547,Z3547⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3566,Z6906,(R u1 Z6 1)⟩,⟨Z1095,Z4494,Z1095,Z1095⟩,⟨Z1827,(R Z5331 u84 84),Z1827,Z1827⟩,⟨(R u113 Z2549 113),Z6160,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u12 Z161 12),Z3811,(R Z7151 u64 64),(R u12 Z161 12)⟩,⟨(R u93 Z1299 93),(R Z4762 u72 72),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u103 (R Z2024 u99 99) 103),Z5468,(R u103 (R Z2024 u99 99) 103),(R u103 (R Z2024 u99 99) 103)⟩,⟨Z2785,(R Z6400 u64 64),Z2785,Z2785⟩⟩,⟨⟨(R u65 Z446 65),(R Z4048 u72 72),(R Z7500 u64 64),(R u65 Z446 65)⟩,⟨(R u60 Z1420 60),(R Z4854 u72 72),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R Z2236 u99 99),Z5663,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z3037,(R Z6582 u99 99),Z3037,Z3037⟩⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),(R Z4278 u84 84),(R Z7733 u99 99),(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80)⟩,⟨(R u93 Z1536 93),(R (R Z5203 u79 79) u84 84),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2394 45),Z6004,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3306,Z6737,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3633,Z6984,(R u65 Z29 65)⟩,⟨(R Z1145 u88 88),Z4548,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1857,(R Z5358 u84 84),Z1857,Z1857⟩,⟨(R u49 Z2586 49),Z6210,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z244,Z3868,Z7240,Z244⟩,⟨Z1342,(R (R Z4784 u72 72) u84 84),Z1342,Z1342⟩,⟨(R u120 (R u103 Z2059 103) 120),Z5515,(R u120 (R u103 Z2059 103) 120),(R u120 (R u103 Z2059 103) 120)⟩,⟨(R u103 Z2829 103),Z6436,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u12 Z513 12),Z4167,(R Z7532 u99 99),(R u12 Z513 12)⟩,⟨(R (R (R Z1463 u76 76) u84 84) u124 124),(R Z4897 u72 72),(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R (R Z1463 u76 76) u84 84) u124 124)⟩,⟨(R u106 Z2269 106),Z5711,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u60 Z3060 60),Z6612,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z908,Z4326,(R Z7770 u99 99),Z908⟩,⟨(R u93 Z1592 93),(R Z5225 u79 79),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6036,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3352,(R Z6778 u64 64),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3689,Z7045,(R u65 Z62 65)⟩,⟨Z1191,Z4599,Z1191,Z1191⟩,⟨(R u109 Z1905 109),(R Z5389 u84 84),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u120 Z2660 120),Z6266,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z293,(R Z3979 u72 72),Z7314,Z293⟩,⟨Z1369,(R Z4804 u72 72),Z1369,Z1369⟩,⟨(R u106 Z2165 106),Z5554,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R u120 (R Z2889 u88 88) 120),Z6520,(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨(R u12 Z569 12),(R Z4200 u79 79),Z7552,(R u12 Z569 12)⟩,⟨(R u93 Z1487 93),Z5093,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2317 109),Z5781,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3158,(R Z6652 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R Z983 u84 84),Z4374,Z7818,(R Z983 u84 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5256 u79 79),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2493 49),Z6078,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3439,Z6833,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3758,Z7090,(R u1 Z101 1)⟩,⟨(R u24 Z1212 24),Z4702,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z1962,Z5433,Z1962,Z1962⟩,⟨(R u120 Z2762 120),(R Z6366 u99 99),(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z354,(R Z4007 u72 72),Z7371,Z354⟩,⟨Z1400,(R Z4828 u72 72),Z1400,Z1400⟩,⟨(R u106 Z2188 106),Z5608,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨Z2979,Z6552,Z2979,Z2979⟩⟩,⟨⟨Z671,(R Z4235 u79 79),Z7692,Z671⟩,⟨(R u29 Z1504 29),Z5152,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2338 45),Z5964,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3237,Z6683,Z3237,Z3237⟩⟩,⟨⟨(R u24 Z1001 24),Z4432,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u106 Z1755 106),(R Z5305 u79 79),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u113 Z2517 113),Z6118,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3495,Z6858,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3575,Z6946,(R u1 Z13 1)⟩,⟨(R u24 Z1111 24),Z4510,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1831,(R Z5339 u84 84),Z1831,Z1831⟩,⟨(R u113 Z2553 113),Z6178,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3820,Z7177,(R (R Z190 u72 72) u84 84)⟩,⟨Z1321,(R (R (R Z4768 u72 72) u79 79) u84 84),Z1321,Z1321⟩,⟨(R u103 (R Z2028 u99 99) 103),Z5476,(R u103 (R Z2028 u99 99) 103),(R u103 (R Z2028 u99 99) 103)⟩,⟨(R (R Z2811 u39 39) u56 56),Z6412,(R (R Z2811 u39 39) u56 56),(R (R Z2811 u39 39) u56 56)⟩⟩,⟨⟨Z459,(R Z4128 u84 84),Z7516,Z459⟩,⟨Z1424,(R Z4862 u72 72),Z1424,Z1424⟩,⟨(R Z2240 u99 99),Z5671,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨Z3043,(R Z6590 u99 99),Z3043,Z3043⟩⟩,⟨⟨(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),(R Z4295 u84 84),Z7741,(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80)⟩,⟨(R u29 Z1556 29),(R Z5209 u79 79),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6012,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3318,Z6748,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3642,(R Z7000 u64 64),(R u65 Z34 65)⟩,⟨(R u24 Z1151 24),Z4555,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z1861,(R Z5364 u84 84),Z1861,Z1861⟩,⟨(R u49 Z2590 49),Z6218,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z261,Z3876,Z7254,Z261⟩,⟨Z1348,(R (R Z4788 u72 72) u84 84),Z1348,Z1348⟩,⟨Z2067,Z5522,Z2067,Z2067⟩,⟨(R u120 Z2867 120),(R Z6448 u64 64),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u12 Z521 12),Z4183,(R Z7537 u99 99),(R u12 Z521 12)⟩,⟨(R u29 Z1469 29),(R Z5063 u79 79),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R (R Z2293 u76 76) u124 124),Z5719,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R u60 Z3067 60),Z6620,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R Z931 u84 84),Z4333,(R Z7777 u99 99),(R Z931 u84 84)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5233 u79 79),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨Z2472,Z6050,Z2472,Z2472⟩,⟨Z3372,Z6799,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3718,(R Z7059 u99 99),(R u65 Z66 65)⟩,⟨(R Z1195 u88 88),Z4614,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1936,(R Z5410 u84 84),Z1936,Z1936⟩,⟨(R u113 Z2708 113),Z6278,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z297 u72 72),(R (R Z3984 u72 72) u79 79),Z7330,(R Z297 u72 72)⟩,⟨Z1382,(R Z4812 u72 72),Z1382,Z1382⟩,⟨(R u106 Z2174 106),Z5575,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨Z2893,Z6528,Z2893,Z2893⟩⟩,⟨⟨(R u12 Z579 12),(R Z4206 u79 79),(R Z7560 u64 64),(R u12 Z579 12)⟩,⟨(R u93 Z1491 93),Z5102,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2321 109),Z5805,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3182 u64 64),Z6660,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z988,Z4386,Z7835,Z988⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5262 u79 79),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2505 49),Z6086,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3455,(R Z6838 u64 64),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3762,Z7099,(R u65 Z115 65)⟩,⟨(R (R u24 Z1223 24) u56 56),Z4707,(R (R u24 Z1223 24) u56 56),(R (R u24 Z1223 24) u56 56)⟩,⟨Z1968,Z5442,Z1968,Z1968⟩,⟨Z2769,Z6374,Z2769,Z2769⟩⟩,⟨⟨Z360,(R Z4015 u72 72),(R Z7382 u64 64),Z360⟩,⟨Z1404,(R Z4836 u72 72),Z1404,Z1404⟩,⟨Z2199,Z5616,Z2199,Z2199⟩,⟨(R u106 Z2992 106),Z6560,(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨(R Z695 u16 16),(R Z4250 u79 79),(R Z7703 u99 99),(R Z695 u16 16)⟩,⟨(R u29 Z1508 29),Z5164,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2358 109),Z5976,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3259,Z6694,Z3259,Z3259⟩⟩,⟨⟨Z1005,Z4447,Z1005,Z1005⟩,⟨(R Z1788 u39 39),(R Z5314 u84 84),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2521 113),Z6132,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3501,Z6864,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3614,Z6951,(R u65 Z21 65)⟩,⟨Z1128,Z4516,Z1128,Z1128⟩,⟨Z1835,(R Z5346 u84 84),Z1835,Z1835⟩,⟨(R u113 Z2557 113),Z6192,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z194,Z3830,Z7202,Z194⟩,⟨Z1328,(R (R Z4772 u72 72) u79 79),Z1328,Z1328⟩,⟨Z2043,Z5497,Z2043,Z2043⟩,⟨(R u120 Z2817 120),Z6420,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z491,Z4138,Z7523,Z491⟩,⟨(R u60 Z1428 60),(R Z4870 u72 72),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u12 Z2249 12),Z5679,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R Z3047 u124 124),(R (R Z6598 u64 64) u99 99),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4310 u84 84),Z7748,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1566 29),(R Z5213 u79 79),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6020,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3327,Z6756,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3651,Z7009,(R u1 Z38 1)⟩,⟨(R u24 Z1156 24),Z4568,(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨(R Z1865 u99 99),(R Z5373 u84 84),(R Z1865 u99 99),(R Z1865 u99 99)⟩,⟨(R u113 Z2605 113),(R Z6232 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z268,Z3880,(R Z7277 u64 64),Z268⟩,⟨Z1355,(R (R Z4794 u72 72) u84 84),Z1355,Z1355⟩,⟨(R u45 Z2096 45),Z5531,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u120 Z2872 120),(R Z6500 u99 99),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z558,(R (R Z4190 u79 79) u84 84),Z7542,Z558⟩,⟨(R u29 Z1475 29),(R Z5079 u84 84),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2301 45),Z5742,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R (R u60 Z3077 60) u64 64),Z6630,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z936,Z4350,(R Z7789 u99 99),Z936⟩,⟨(R u80 Z1644 80),(R Z5238 u79 79),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2478,Z6062,Z2478,Z2478⟩,⟨Z3384,Z6810,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3724,(R Z7067 u64 64),(R u65 Z70 65)⟩,⟨(R Z1199 u88 88),Z4619,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1945,Z5419,Z1945,Z1945⟩,⟨(R u113 Z2720 113),(R Z6290 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z308,(R Z3992 u72 72),Z7346,Z308⟩,⟨Z1388,(R Z4816 u72 72),Z1388,Z1388⟩,⟨(R u106 Z2178 106),Z5586,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u113 Z2933 113),(R Z6536 u99 99),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R Z4215 u79 79),Z7582,(R (R u12 Z588 12) u16 16)⟩,⟨(R u93 Z1495 93),Z5113,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2325 109),Z5855,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3207,Z6668,Z3207,Z3207⟩⟩,⟨⟨Z993,Z4414,Z993,Z993⟩,⟨Z1735,(R Z5275 u79 79),Z1735,Z1735⟩,⟨(R u113 Z2509 113),Z6094,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3462,Z6842,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3767,Z7126,(R u65 Z126 65)⟩,⟨Z1254,(R (R Z4751 u72 72) u79 79),Z1254,Z1254⟩,⟨Z1974,Z5449,Z1974,Z1974⟩,⟨(R u120 Z2773 120),Z6382,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u24 Z369 24),(R Z4030 u72 72),Z7490,(R u24 Z369 24)⟩,⟨Z1409,(R Z4840 u72 72),Z1409,Z1409⟩,⟨Z2212,Z5638,Z2212,Z2212⟩,⟨(R u60 Z3004 60),(R Z6568 u64 64),(R u60 Z3004 60),(R u60 Z3004 60)⟩⟩,⟨⟨(R u80 Z712 80),(R Z4256 u84 84),Z7710,(R u80 Z712 80)⟩,⟨(R u93 Z1528 93),(R (R Z5193 u79 79) u84 84),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 (R u106 Z2362 106) 109),Z5988,(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,⟨(R u120 Z3292 120),(R Z6708 u64 64),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨Z1009,Z4452,Z1009,Z1009⟩,⟨Z1819,(R Z5318 u84 84),Z1819,Z1819⟩,⟨(R u49 Z2525 49),Z6140,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3531,(R Z6883 u64 64),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3618,Z6956,(R u65 Z25 65)⟩,⟨Z1140,Z4535,Z1140,Z1140⟩,⟨Z1840,(R Z5352 u84 84),Z1840,Z1840⟩,⟨(R u49 Z2576 49),(R Z6200 u99 99),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3860,Z7209,(R u65 Z226 65)⟩,⟨Z1335,(R (R Z4778 u72 72) u79 79),Z1335,Z1335⟩,⟨(R (R Z2053 u39 39) u56 56),Z5508,(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨(R u120 (R u103 Z2821 103) 120),Z6428,(R u120 (R u103 Z2821 103) 120),(R u120 (R u103 Z2821 103) 120)⟩⟩,⟨⟨(R u106 Z503 106),Z4151,Z7528,(R u106 Z503 106)⟩,⟨(R u60 (R u12 Z1433 12) 60),(R Z4889 u72 72),(R u60 (R u12 Z1433 12) 60),(R u60 (R u12 Z1433 12) 60)⟩,⟨(R u60 Z2259 60),Z5700,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3051,Z6604,Z3051,Z3051⟩⟩,⟨⟨Z883,Z4318,Z7761,Z883⟩,⟨(R u93 Z1580 93),(R Z5221 u79 79),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R Z2457 u16 16),(R Z6028 u64 64),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3337,(R Z6770 u99 99),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3656,Z7017,(R u1 Z42 1)⟩,⟨Z1167,Z4584,Z1167,Z1167⟩,⟨(R Z1869 u99 99),(R Z5381 u84 84),(R Z1869 u99 99),(R Z1869 u99 99)⟩,⟨(R Z2626 u99 99),Z6254,(R Z2626 u99 99),(R Z2626 u99 99)⟩⟩,⟨⟨Z282,Z3885,Z7309,Z282⟩,⟨Z1359,(R Z4800 u72 72),Z1359,Z1359⟩,⟨(R u109 Z2121 109),Z5542,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u120 Z2880 120),Z6512,(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4195 u79 79),Z7547,(R Z562 u76 76)⟩,⟨(R u29 Z1483 29),Z5088,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2313 109),Z5760,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6638,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z962,Z4366,(R Z7802 u64 64),Z962⟩,⟨(R Z1654 u88 88),(R Z5248 u79 79),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2482,Z6070,Z2482,Z2482⟩,⟨Z3432,Z6829,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3738,(R Z7086 u99 99),(R u1 Z91 1)⟩,⟨(R u24 Z1204 24),Z4687,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z1950,Z5425,Z1950,Z1950⟩,⟨Z2743,Z6358,Z2743,Z2743⟩⟩,⟨⟨(R Z325 u39 39),(R Z4000 u72 72),(R Z7362 u99 99),(R Z325 u39 39)⟩,⟨Z1392,(R Z4824 u72 72),Z1392,Z1392⟩,⟨(R u106 Z2184 106),Z5598,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨Z2946,Z6544,Z2946,Z2946⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4220 u79 79),(R Z7622 u64 64),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1500,Z5132,Z1500,Z1500⟩,⟨(R u45 Z2331 45),Z5954,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3232 u64 64),Z6678,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z997,Z4419,Z997,Z997⟩,⟨Z1750,(R Z5284 u79 79),Z1750,Z1750⟩,⟨(R u113 Z2513 113),Z6102,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3467,(R Z6850 u99 99),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3795,(R Z7139 u99 99),(R u12 Z146 12)⟩,⟨(R u93 Z1286 93),(R Z4755 u72 72),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u103 Z2007 103),Z5458,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2777,Z6390,Z2777,Z2777⟩⟩,⟨⟨(R u1 Z408 1),(R Z4043 u72 72),Z7494,(R u1 Z408 1)⟩,⟨(R u12 Z1416 12),(R Z4848 u72 72),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨Z2221,Z5652,Z2221,Z2221⟩,⟨(R u60 Z3009 60),(R Z6575 u99 99),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4270 u84 84),(R Z7717 u64 64),(R Z747 u16 16)⟩,⟨(R u93 Z1532 93),(R (R Z5197 u79 79) u84 84),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2382,(R Z5996 u99 99),Z2382,Z2382⟩,⟨(R u120 Z3299 120),(R Z6722 u99 99),(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩,⟨⟨(R u93 Z1077 93),Z4471,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1823,(R Z5327 u84 84),Z1823,Z1823⟩,⟨(R u49 Z2529 49),Z6150,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3550,Z6893,Z3550,Z3550⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3569,Z6909,(R u1 Z7 1)⟩,⟨Z1102,Z4495,Z1102,Z1102⟩,⟨Z1828,(R Z5334 u84 84),Z1828,Z1828⟩,⟨(R u113 Z2550 113),(R Z6166 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z164,Z3813,Z7152,Z164⟩,⟨Z1304,(R Z4763 u72 72),Z1304,Z1304⟩,⟨(R u103 (R Z2025 u99 99) 103),Z5471,(R u103 (R Z2025 u99 99) 103),(R u103 (R Z2025 u99 99) 103)⟩,⟨Z2787,Z6406,Z2787,Z2787⟩⟩,⟨⟨(R u65 Z447 65),(R Z4123 u79 79),Z7512,(R u65 Z447 65)⟩,⟨(R u12 Z1421 12),(R Z4857 u72 72),(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R Z2237 u99 99),Z5666,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z3038,(R Z6584 u99 99),Z3038,Z3038⟩⟩,⟨⟨(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80),(R Z4280 u84 84),(R Z7734 u99 99),(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80)⟩,⟨Z1553,(R (R Z5206 u79 79) u84 84),Z1553,Z1553⟩,⟨(R u45 Z2395 45),Z6006,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u120 Z3310 120),Z6740,(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3635,Z6987,(R u65 Z30 65)⟩,⟨(R Z1147 u88 88),Z4551,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1858,(R Z5361 u84 84),Z1858,Z1858⟩,⟨(R u49 Z2587 49),Z6212,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z247,Z3873,Z7241,Z247⟩,⟨Z1344,(R (R Z4785 u72 72) u84 84),Z1344,Z1344⟩,⟨(R u103 Z2061 103),Z5516,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u103 Z2830 103),Z6438,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u12 Z517 12),Z4171,(R Z7533 u99 99),(R u12 Z517 12)⟩,⟨(R (R (R Z1464 u76 76) u84 84) u124 124),(R Z4903 u72 72),(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R (R Z1464 u76 76) u84 84) u124 124)⟩,⟨(R u106 Z2270 106),Z5712,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u60 Z3061 60),Z6614,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z926,Z4327,(R Z7774 u99 99),Z926⟩,⟨(R u93 Z1594 93),(R Z5226 u79 79),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u80 Z2468 80),Z6038,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3353,Z6793,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3690,Z7054,(R u65 Z63 65)⟩,⟨Z1192,Z4600,Z1192,Z1192⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z5403 u84 84),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u120 Z2666 120),Z6270,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R Z294 u72 72),(R Z3980 u72 72),Z7318,(R Z294 u72 72)⟩,⟨Z1370,(R Z4807 u72 72),Z1370,Z1370⟩,⟨(R u106 Z2170 106),Z5557,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u120 (R Z2890 u88 88) 120),Z6522,(R u120 (R Z2890 u88 88) 120),(R u120 (R Z2890 u88 88) 120)⟩⟩,⟨⟨(R u12 Z573 12),(R Z4202 u79 79),Z7555,(R u12 Z573 12)⟩,⟨(R u93 Z1488 93),Z5096,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2318 109),Z5782,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3179 u64 64),Z6654,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R Z984 u84 84),Z4378,Z7821,(R Z984 u84 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5257 u79 79),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2494 49),Z6080,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3451,Z6834,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3759,Z7092,(R u1 Z102 1)⟩,⟨(R u24 Z1213 24),Z4703,(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨Z1963,Z5434,Z1963,Z1963⟩,⟨(R u120 Z2763 120),(R Z6368 u99 99),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R u24 Z356 24),(R Z4009 u72 72),Z7375,(R u24 Z356 24)⟩,⟨Z1401,(R Z4829 u72 72),Z1401,Z1401⟩,⟨Z2189,Z5611,Z2189,Z2189⟩,⟨(R u106 Z2982 106),Z6554,(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨(R Z692 u16 16),(R Z4246 u79 79),(R Z7696 u64 64),(R Z692 u16 16)⟩,⟨(R u29 Z1505 29),Z5155,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2339 45),Z5966,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3242,Z6684,Z3242,Z3242⟩⟩,⟨⟨(R u24 Z1002 24),Z4434,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u106 Z1756 106),(R Z5306 u79 79),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u113 Z2518 113),Z6120,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3496,Z6859,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3589,Z6948,(R u1 Z18 1)⟩,⟨Z1114,Z4511,Z1114,Z1114⟩,⟨Z1832,(R Z5341 u84 84),Z1832,Z1832⟩,⟨(R u113 Z2554 113),Z6180,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3821,Z7180,(R (R Z191 u76 76) u84 84)⟩,⟨Z1322,(R (R Z4769 u72 72) u79 79),Z1322,Z1322⟩,⟨(R u103 (R Z2029 u99 99) 103),Z5479,(R u103 (R Z2029 u99 99) 103),(R u103 (R Z2029 u99 99) 103)⟩,⟨(R (R Z2812 u39 39) u56 56),(R Z6414 u99 99),(R (R Z2812 u39 39) u56 56),(R (R Z2812 u39 39) u56 56)⟩⟩,⟨⟨(R u12 Z460 12),Z4130,Z7517,(R u12 Z460 12)⟩,⟨(R u12 Z1425 12),(R Z4863 u72 72),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R Z2241 u99 99),Z5674,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3044,(R Z6592 u99 99),Z3044,Z3044⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R Z4296 u84 84),Z7742,(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u29 Z1557 29),(R Z5210 u79 79),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2411 109),Z6014,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3319,Z6750,Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z35,Z3644,(R Z7001 u99 99),Z35⟩,⟨(R u24 Z1153 24),Z4556,(R u24 Z1153 24),(R u24 Z1153 24)⟩,⟨Z1862,(R Z5367 u84 84),Z1862,Z1862⟩,⟨(R u49 Z2591 49),Z6224,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z262,Z3877,(R Z7258 u99 99),Z262⟩,⟨Z1349,(R (R Z4789 u72 72) u84 84),Z1349,Z1349⟩,⟨(R u120 Z2068 120),Z5526,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u120 Z2868 120),Z6494,(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨(R u12 Z522 12),Z4184,Z7539,(R u12 Z522 12)⟩,⟨(R u29 Z1471 29),(R Z5067 u79 79),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2297 45),Z5723,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u60 Z3068 60),Z6624,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R Z932 u84 84),Z4334,(R (R Z7781 u64 64) u99 99),(R Z932 u84 84)⟩,⟨(R u80 Z1638 80),(R Z5234 u79 79),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u80 Z2474 80),Z6052,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3373,Z6800,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3719,Z7060,(R u65 Z67 65)⟩,⟨(R Z1196 u88 88),Z4615,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1937,(R Z5411 u84 84),Z1937,Z1937⟩,⟨(R u113 Z2713 113),Z6284,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z298,(R (R Z3986 u72 72) u84 84),(R Z7331 u64 64),Z298⟩,⟨Z1383,(R Z4813 u72 72),Z1383,Z1383⟩,⟨(R u106 Z2175 106),Z5576,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u49 Z2895 49),(R Z6530 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u12 Z580 12),(R Z4208 u79 79),Z7562,(R u12 Z580 12)⟩,⟨(R u93 Z1492 93),Z5105,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2322 109),Z5806,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3183,Z6662,Z3183,Z3183⟩⟩,⟨⟨(R u24 Z990 24),Z4388,Z7844,(R u24 Z990 24)⟩,⟨Z1712,(R Z5268 u79 79),Z1712,Z1712⟩,⟨(R u113 Z2506 113),Z6088,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3456,(R Z6839 u99 99),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3763,(R Z7106 u64 64),(R u65 Z116 65)⟩,⟨(R (R u24 Z1224 24) u56 56),Z4730,(R (R u24 Z1224 24) u56 56),(R (R u24 Z1224 24) u56 56)⟩,⟨Z1969,Z5444,Z1969,Z1969⟩,⟨Z2770,Z6376,Z2770,Z2770⟩⟩,⟨⟨(R u24 Z363 24),(R Z4016 u72 72),Z7386,(R u24 Z363 24)⟩,⟨Z1406,(R Z4837 u72 72),Z1406,Z1406⟩,⟨Z2209,Z5619,Z2209,Z2209⟩,⟨(R Z2994 u124 124),Z6562,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u80 Z708 80),(R Z4251 u79 79),(R (R Z7704 u64 64) u99 99),(R u80 Z708 80)⟩,⟨(R u29 Z1509 29),Z5181,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2359 109),Z5978,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3260,Z6696,Z3260,Z3260⟩⟩,⟨⟨(R u24 Z1006 24),Z4448,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1789,(R Z5315 u84 84),Z1789,Z1789⟩,⟨Z2522,(R Z6134 u99 99),Z2522,Z2522⟩,⟨Z3505,(R Z6868 u64 64),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3615,Z6952,(R u65 Z22 65)⟩,⟨Z1131,Z4519,Z1131,Z1131⟩,⟨Z1836,(R Z5347 u84 84),Z1836,Z1836⟩,⟨(R u113 Z2558 113),Z6194,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3854,Z7205,(R u1 Z195 1)⟩,⟨Z1329,(R (R Z4773 u72 72) u79 79),Z1329,Z1329⟩,⟨Z2045,Z5498,Z2045,Z2045⟩,⟨(R u120 Z2818 120),Z6422,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R u106 Z492 106),Z4140,Z7524,(R u106 Z492 106)⟩,⟨(R u60 (R u12 Z1429 12) 60),(R Z4871 u72 72),(R u60 (R u12 Z1429 12) 60),(R u60 (R u12 Z1429 12) 60)⟩,⟨(R u60 Z2250 60),Z5693,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R Z3048 u124 124),(R (R Z6600 u64 64) u99 99),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4312 u84 84),Z7749,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1567 29),(R Z5216 u79 79),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2435,Z6022,Z2435,Z2435⟩,⟨Z3328,Z6757,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3652,Z7011,(R u1 Z39 1)⟩,⟨(R u24 Z1158 24),Z4571,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R Z1866 u99 99),(R Z5376 u84 84),(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨(R u113 Z2612 113),Z6238,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z269,Z3881,Z7285,Z269⟩,⟨Z1356,(R (R Z4797 u72 72) u84 84),Z1356,Z1356⟩,⟨(R u109 (R u106 Z2110 106) 109),Z5532,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R u120 Z2874 120),Z6504,(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),(R (R Z4191 u79 79) u84 84),Z7543,(R (R Z559 u76 76) u79 79)⟩,⟨(R u29 Z1476 29),(R Z5082 u84 84),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2302 45),Z5755,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R (R u60 Z3078 60) u64 64),Z6632,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z941,Z4352,Z7797,Z941⟩,⟨Z1645,(R Z5241 u79 79),Z1645,Z1645⟩,⟨(R u80 Z2479 80),Z6064,(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨Z3385,Z6811,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3733,Z7082,(R u65 Z71 65)⟩,⟨Z1200,Z4620,Z1200,Z1200⟩,⟨Z1946,Z5420,Z1946,Z1946⟩,⟨Z2731,(R Z6292 u64 64),Z2731,Z2731⟩⟩,⟨⟨Z321,(R Z3994 u72 72),Z7347,Z321⟩,⟨Z1389,(R Z4817 u72 72),Z1389,Z1389⟩,⟨(R u106 Z2180 106),Z5587,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u113 Z2934 113),Z6538,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R Z4216 u79 79),(R Z7587 u64 64),(R (R u12 Z590 12) u16 16)⟩,⟨(R u93 Z1496 93),Z5117,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2326 109),Z5856,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3208,(R Z6672 u64 64),Z3208,Z3208⟩⟩,⟨⟨(R u24 Z994 24),Z4415,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R Z1736 u42 42),(R Z5276 u79 79),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2510 113),Z6096,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3463,(R Z6847 u64 64),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3773,(R Z7127 u64 64),(R u65 Z128 65)⟩,⟨(R u29 Z1255 29),(R (R Z4752 u72 72) u84 84),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1975,Z5453,Z1975,Z1975⟩,⟨(R u120 Z2774 120),Z6384,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R u24 Z372 24),(R Z4031 u72 72),Z7491,(R u24 Z372 24)⟩,⟨Z1412,(R Z4843 u72 72),Z1412,Z1412⟩,⟨Z2213,Z5641,Z2213,Z2213⟩,⟨(R u60 Z3005 60),(R Z6570 u99 99),(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨Z722,(R Z4258 u84 84),(R Z7711 u64 64),Z722⟩,⟨(R u93 Z1529 93),(R (R Z5194 u79 79) u84 84),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2363 109),Z5990,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3293,(R Z6712 u64 64),Z3293,Z3293⟩⟩,⟨⟨Z1042,Z4466,Z1042,Z1042⟩,⟨Z1820,(R Z5321 u84 84),Z1820,Z1820⟩,⟨(R u49 Z2526 49),Z6142,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3545,Z6885,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3619,Z6957,(R u65 Z26 65)⟩,⟨(R Z1142 u88 88),Z4536,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1842,(R Z5353 u84 84),Z1842,Z1842⟩,⟨(R u49 Z2577 49),Z6202,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3861,Z7212,(R u65 Z227 65)⟩,⟨Z1336,(R (R Z4779 u72 72) u79 79),Z1336,Z1336⟩,⟨(R (R Z2055 u39 39) u56 56),Z5509,(R (R Z2055 u39 39) u56 56),(R (R Z2055 u39 39) u56 56)⟩,⟨(R u120 Z2822 120),Z6430,(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨(R u106 Z504 106),Z4152,Z7529,(R u106 Z504 106)⟩,⟨Z1440,(R Z4892 u72 72),Z1440,Z1440⟩,⟨(R u12 Z2260 12),Z5701,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u60 Z3054 60),Z6606,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z894,Z4320,(R Z7762 u64 64),Z894⟩,⟨(R u93 Z1581 93),(R Z5222 u79 79),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6030,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3339,Z6771,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3671,Z7029,(R u1 Z43 1)⟩,⟨Z1186,Z4586,Z1186,Z1186⟩,⟨Z1870,(R Z5384 u84 84),Z1870,Z1870⟩,⟨Z2628,(R Z6258 u99 99),Z2628,Z2628⟩⟩,⟨⟨Z290,Z3886,Z7310,Z290⟩,⟨Z1360,(R Z4801 u72 72),Z1360,Z1360⟩,⟨(R u109 Z2122 109),Z5545,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u120 Z2883 120),Z6514,(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),(R Z4196 u79 79),Z7548,(R (R Z563 u76 76) u79 79)⟩,⟨(R u93 Z1484 93),Z5089,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2314 109),Z5774,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6644,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z979,Z4368,(R Z7807 u64 64),Z979⟩,⟨Z1659,(R Z5249 u79 79),Z1659,Z1659⟩,⟨(R u49 Z2490 49),Z6072,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3433,(R Z6830 u99 99),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3739,Z7087,(R u1 Z92 1)⟩,⟨(R u24 Z1206 24),Z4688,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z1953,Z5426,Z1953,Z1953⟩,⟨Z2752,Z6360,Z2752,Z2752⟩⟩,⟨⟨(R u103 Z342 103),(R Z4002 u72 72),(R Z7363 u99 99),(R u103 Z342 103)⟩,⟨Z1394,(R Z4825 u72 72),Z1394,Z1394⟩,⟨(R u106 Z2185 106),Z5599,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u60 Z2947 60),Z6546,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4231 u79 79),Z7625,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1501 29),Z5138,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2332 45),Z5956,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3233 u64 64),Z6680,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z998,Z4420,Z998,Z998⟩,⟨Z1751,(R Z5298 u79 79),Z1751,Z1751⟩,⟨(R u113 Z2514 113),Z6106,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3488,(R (R Z6855 u64 64) u99 99),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3799,(R Z7143 u99 99),(R u12 Z158 12)⟩,⟨(R u93 Z1287 93),(R Z4757 u72 72),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u103 Z2012 103),Z5459,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨Z2778,Z6392,Z2778,Z2778⟩⟩,⟨⟨(R u65 Z434 65),(R Z4044 u72 72),Z7495,(R u65 Z434 65)⟩,⟨(R u60 Z1417 60),(R Z4849 u72 72),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2222,Z5653,Z2222,Z2222⟩,⟨Z3011,(R Z6576 u99 99),Z3011,Z3011⟩⟩,⟨⟨(R Z748 u16 16),(R Z4273 u84 84),(R Z7722 u64 64),(R Z748 u16 16)⟩,⟨(R u93 Z1533 93),(R (R Z5198 u79 79) u84 84),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2383 45),Z5998,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3300,Z6723,Z3300,Z3300⟩⟩,⟨⟨(R u93 Z1082 93),Z4477,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1824,(R Z5328 u84 84),Z1824,Z1824⟩,⟨(R u49 Z2530 49),Z6154,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3555,Z6894,Z3555,Z3555⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37959 ok37959)
