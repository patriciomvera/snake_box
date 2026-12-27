import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s35575 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3219847) (lf 114360350015526) (lf 57349)) (node (lf 15637815461) (lf 783720897659125804) (lf 15637815461) (lf 15637815461)) (node (lf 581699) (lf 9298059818845317169180) (lf 581699) (lf 581699)) (node (lf 1876163) (lf 140754334187576) (lf 1876163) (lf 1876163))) (node (node (lf 13490004101) (lf 3408193) (lf 8707836081472738623544) (lf 13490004101)) (node (lf 8781505959783715651750) (lf 918844288233209928) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 130306155323595) (lf 9298077846437966217268) (lf 130306155323595) (lf 130306155323595)) (node (lf 15906726059) (lf 5534689829625983565832) (lf 15906726059) (lf 15906726059))) (node (node (lf 12147925125) (lf 3219847) (lf 9076770976141740277840) (lf 12147925125)) (node (lf 65424767508503) (lf 16107044894) (lf 65424767508503) (lf 65424767508503)) (node (lf 1098999269854691476) (lf 10403020812) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 62129454063665) (lf 9002803818478277361676) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1286173) (lf 774702703288090648) (lf 1286173) (lf 1286173)) (node (lf 1466539) (lf 138553498501216) (lf 1466539) (lf 1466539)) (node (lf 2056413) (lf 1130538756467507222) (lf 2056413) (lf 2056413)) (node (lf 7986913369) (lf 91269531746326) (lf 7986913369) (lf 7986913369)))) (node (node (node (lf 1597579) (lf 3162391) (lf 101166881374256) (lf 1597579)) (node (lf 7181033515) (lf 1135001672419401772) (lf 7181033515) (lf 7181033515)) (node (lf 127008023060679) (lf 900825483422728222) (lf 127008023060679) (lf 127008023060679)) (node (lf 7852630117) (lf 16846340214) (lf 7852630117) (lf 7852630117))) (node (node (lf 112711552835723) (lf 3490125) (lf 129755660517446) (lf 112711552835723)) (node (lf 132503030849709) (lf 1080981565829988419) (lf 132503030849709) (lf 132503030849709)) (node (lf 14027382927) (lf 7896125307828606435400) (lf 14027382927) (lf 14027382927)) (node (lf 139104127639725) (lf 91268592222216) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 118209782161559) (lf 10201096216) (lf 9076897081329353392216) (lf 118209782161559)) (node (lf 135801968418967) (lf 105564793733166) (lf 135801968418967) (lf 135801968418967)) (node (lf 135804250415303) (lf 738675560569667598) (lf 135804250415303) (lf 135804250415303)) (node (lf 141303419347177) (lf 7674521152677973508110) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 4362313753) (lf 89620666892316) (lf 4362313753) (lf 4362313753)) (node (lf 8389107757) (lf 7084324427007554584600) (lf 8389107757) (lf 8389107757)) (node (lf 8389369933) (lf 1130537657895387172) (lf 8389369933) (lf 8389369933)) (node (lf 1007723) (lf 114359276273686) (lf 1007723) (lf 1007723)))) (node (node (node (lf 1105927) (lf 3309863) (lf 8560181059691454447664) (lf 1105927)) (node (lf 90673421238059478307651596) (lf 918833290969448500) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 12101532535098593321030) (lf 7527136367765052981292) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 7449927719) (lf 1130522267685158992) (lf 7449927719) (lf 7449927719))) (node (node (lf 9961448981879698046982) (lf 3490145) (lf 135254426697816) (lf 9961448981879698046982)) (node (lf 16308953267) (lf 98966247473176) (lf 16308953267) (lf 16308953267)) (node (lf 1712209) (lf 1130493675550572552) (lf 1712209) (lf 1712209)) (node (lf 9298226494919463764140) (lf 127552476479496) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 5972893719) (lf 12885450816) (lf 5972893719) (lf 5972893719)) (node (lf 35737953542169) (lf 139650057355316) (lf 35737953542169) (lf 35737953542169)) (node (lf 53332287348761) (lf 1130537656418992142) (lf 53332287348761) (lf 53332287348761)) (node (lf 16577880275) (lf 127552879132686) (lf 16577880275) (lf 16577880275))) (node (node (lf 10773348927598900822020) (lf 1134996726765027356) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8523358271) (lf 9371810764144247308312) (lf 8523358271) (lf 8523358271)) (node (lf 8523604055) (lf 1071947981182058534) (lf 8523604055) (lf 8523604055)) (node (lf 9335178535360133824700) (lf 1153049058022850582) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 13355835527) (lf 3424565) (lf 1153052358302613552) (lf 13355835527)) (node (lf 26941189316623) (lf 1080963977066709046) (lf 26941189316623) (lf 26941189316623)) (node (lf 1044953874766045320) (lf 8855256906177794457646) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 7584161895) (lf 1130537662458789992) (lf 7584161895) (lf 7584161895))) (node (node (lf 10182836931263069331460) (lf 3375473) (lf 9002947965552190685254) (lf 10182836931263069331460)) (node (lf 99517816152213) (lf 109961632350236) (lf 99517816152213) (lf 99517816152213)) (node (lf 132506252353737) (lf 1130533257969762312) (lf 132506252353737) (lf 132506252353737)) (node (lf 140203773485231) (lf 8560262102494514708488) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 101715094462601) (lf 16107044931) (lf 101715094462601) (lf 101715094462601)) (node (lf 499763) (lf 112163608428616) (lf 499763) (lf 499763)) (node (lf 123709622395033) (lf 1130493676490096662) (lf 123709622395033) (lf 123709622395033)) (node (lf 8523800631) (lf 9002803822876323872788) (lf 8523800631) (lf 8523800631))) (node (node (lf 12282290311) (lf 107215269134366) (lf 12282290311) (lf 12282290311)) (node (lf 4362575921) (lf 7527046286976412385308) (lf 4362575921) (lf 4362575921)) (node (lf 123709890961617) (lf 1130534360165761072) (lf 123709890961617) (lf 123709890961617)) (node (lf 141304359002305) (lf 7969885242734605287460) (lf 141304359002305) (lf 141304359002305))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3514795) (lf 130853024677926) (lf 77978150488493595035746308)) (node (lf 12416589961) (lf 878300894926897196) (lf 12416589961) (lf 12416589961)) (node (lf 1663171) (lf 810742494416699422) (lf 1663171) (lf 1663171)) (node (lf 1892547) (lf 16846028880) (lf 1892547) (lf 1892547))) (node (node (lf 9597722763) (lf 3547567) (lf 8781695115361749106744) (lf 9597722763)) (node (lf 8781505959233624260750) (lf 1135017070347386952) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130306155323533) (lf 8265006136212335362102) (lf 130306155323533) (lf 130306155323533)) (node (lf 62129722712141) (lf 7969660047360073564168) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 47830836387863) (lf 3441021) (lf 1153049061915164752) (lf 47830836387863)) (node (lf 93696104730989123407855654) (lf 98967589650476) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1761367) (lf 936833944040112140) (lf 1761367) (lf 1761367)) (node (lf 13577312605488242360368) (lf 118756651761676) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 990878240020267148) (lf 819744752580083736) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 2056363) (lf 139654889193596) (lf 2056363) (lf 2056363)) (node (lf 2056415) (lf 1130504672546062372) (lf 2056415) (lf 2056415)) (node (lf 7986683961) (lf 96767089967126) (lf 7986683961) (lf 7986683961)))) (node (node (node (lf 1089541) (lf 3359007) (lf 8781478938181588418608) (lf 1089541)) (node (lf 11745452171) (lf 819750800632234030) (lf 11745452171) (lf 11745452171)) (node (lf 8486466154191170060422) (lf 1135012667535654942) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16443580645) (lf 1130517868967493702) (lf 16443580645) (lf 16443580645))) (node (node (lf 112711552966797) (lf 3408215) (lf 17181491270) (lf 112711552966797)) (node (lf 12953460909) (lf 1135030262339436640) (lf 12953460909) (lf 12953460909)) (node (lf 16040681671) (lf 9298167929425630068808) (lf 16040681671) (lf 16040681671)) (node (lf 132507057823917) (lf 7305703361494888349704) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 963853893275631750) (lf 13087506460) (lf 1153052362060709992) (lf 963853893275631750)) (node (lf 9076653869361651925158) (lf 123156980039726) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 118211661586583) (lf 1130504671069667342) (lf 118211661586583) (lf 118211661586583)) (node (lf 132507057660081) (lf 91268994875406) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 303139) (lf 878296495806578716) (lf 303139) (lf 303139)) (node (lf 12953559197) (lf 8855211858086892765208) (lf 12953559197) (lf 12953559197)) (node (lf 15101305037) (lf 1130500274633703462) (lf 15101305037) (lf 15101305037)) (node (lf 2056427) (lf 135249997512726) (lf 2056427) (lf 2056427)))) (node (node (node (lf 4764803079) (lf 3440941) (lf 8560262124484747264048) (lf 4764803079)) (node (lf 130304007577765) (lf 1008905283517022260) (lf 130304007577765) (lf 130304007577765)) (node (lf 128107668906183) (lf 7896107278036934131756) (lf 128107668906183) (lf 128107668906183)) (node (lf 16040927463) (lf 140751448268880) (lf 16040927463) (lf 16040927463))) (node (node (lf 1543675923) (lf 3342691) (lf 135255500439656) (lf 1543675923)) (node (lf 31339638579237) (lf 112160387203096) (lf 31339638579237) (lf 31339638579237)) (node (lf 62128917192777) (lf 1130500272620437512) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856929839) (lf 135249057988616) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1677893641) (lf 13423370312) (lf 1677893641) (lf 1677893641)) (node (lf 11511056563710617616408) (lf 117659958689846) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 6510288969) (lf 738675560972320788) (lf 6510288969) (lf 6510288969)) (node (lf 8389566517) (lf 7674737325460087685134) (lf 8389566517) (lf 8389566517))) (node (node (lf 12148056197) (lf 1144021518205829148) (lf 12148056197) (lf 12148056197)) (node (lf 4228243487) (lf 9298059816646293913624) (lf 4228243487) (lf 4228243487)) (node (lf 1843423) (lf 828759096714264624) (lf 1843423) (lf 1843423)) (node (lf 14093884496544902398014) (lf 96768029491236) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 7305658333200028598407) (lf 3473719) (lf 114361557975096) (lf 7305658333200028598407)) (node (lf 34637770711055) (lf 1144021519950659638) (lf 34637770711055) (lf 34637770711055)) (node (lf 15772262603) (lf 9298059828740921819182) (lf 15772262603) (lf 15772262603)) (node (lf 132506789404873) (lf 1130537662727225452) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 99516339626131) (lf 3482023) (lf 9002983994349209714758) (lf 99516339626131)) (node (lf 134702591025301) (lf 131951865233436) (lf 134702591025301) (lf 134702591025301)) (node (lf 1728659) (lf 1130537656016338952) (lf 1728659) (lf 1728659)) (node (lf 16040911023) (lf 8781695088973470040072) (lf 16040911023) (lf 16040911023))) (node (node (lf 119309428007061) (lf 16912449603) (lf 119309428007061) (lf 119309428007061)) (node (lf 516139) (lf 138551887888456) (lf 516139) (lf 516139)) (node (lf 761931) (lf 1130500273559961622) (lf 761931) (lf 761931)) (node (lf 140204310421719) (lf 1153022669609173012) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 11879637157) (lf 117653516083230) (lf 11879637157) (lf 11879637157)) (node (lf 141300197744825) (lf 7379481341585722294300) (lf 141300197744825) (lf 141300197744825)) (node (lf 9445746397716005191888) (lf 1130538758212337712) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 141304224686305) (lf 1153040262869221412) (lf 141304224686305) (lf 141304224686305))))) (node (node (node (node (lf 1335429) (lf 3227913) (lf 7969885243834116915238) (lf 1335429)) (node (lf 828759099600830600) (lf 900814488306475052) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 47833655336967) (lf 819750793317302302) (lf 47833655336967) (lf 47833655336967)) (node (lf 1925283) (lf 16846225512) (lf 1925283) (lf 1925283))) (node (node (lf 13624500363) (lf 3342663) (lf 1153051259327840312) (lf 13624500363)) (node (lf 62126769446959) (lf 1080976071694614604) (lf 62126769446959) (lf 62126769446959)) (node (lf 8707854109071898132620) (lf 9371846809433940754486) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 68727060930637) (lf 82472499068936) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 30238650327047) (lf 3359103) (lf 8781695132953935151192) (lf 30238650327047)) (node (lf 101717107957927) (lf 112161729380396) (lf 101717107957927) (lf 101717107957927)) (node (lf 65426780905495) (lf 1062926486128656396) (lf 65426780905495) (lf 65426780905495)) (node (lf 132507192107217) (lf 8560262104693537964044) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 2080563215) (lf 1008913529116033048) (lf 2080563215) (lf 2080563215)) (node (lf 4362575925) (lf 7379400274593406222360) (lf 4362575925) (lf 4362575925)) (node (lf 1728667) (lf 1130512369127571492) (lf 1728667) (lf 1728667)) (node (lf 7047159865) (lf 9076590800270807924758) (lf 7047159865) (lf 7047159865)))) (node (node (node (lf 2483134469) (lf 3227941) (lf 114361021104176) (lf 2483134469)) (node (lf 1417261) (lf 918829992434565166) (lf 1417261) (lf 1417261)) (node (lf 44535120453641) (lf 8264925065921484406828) (lf 44535120453641) (lf 44535120453641)) (node (lf 16443547813) (lf 1130531063107223622) (lf 16443547813) (lf 16443547813))) (node (node (lf 918828892453707914) (lf 3359067) (lf 130855843250256) (lf 918828892453707914)) (node (lf 1080969475564880044) (lf 1144046257687216240) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 16040648847) (lf 9372081008709192351820) (lf 16040648847) (lf 16040648847)) (node (lf 139104127590605) (lf 7305739390291907379208) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 963870385950048390) (lf 11544059948) (lf 1153055660864077932) (lf 963870385950048390)) (node (lf 9076653868811560468630) (lf 100067638165556) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8191327264458147414166) (lf 936833944174329870) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 141303419117745) (lf 7674638246268285353998) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1351843) (lf 864776894858919964) (lf 1351843) (lf 1351843)) (node (lf 16980091061) (lf 7084360455804573614104) (lf 16980091061) (lf 16980091061)) (node (lf 2072797) (lf 891803996086911014) (lf 2072797) (lf 2072797)) (node (lf 14020088513050675216444) (lf 1153030366324899862) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 4764917767) (lf 3359023) (lf 9076770958549554233392) (lf 4764917767)) (node (lf 130303739076749) (lf 1135006070465912884) (lf 130303739076749) (lf 130303739076749)) (node (lf 119311039013001) (lf 9371846803936382615596) (lf 119311039013001) (lf 119311039013001)) (node (lf 16577847527) (lf 1071975468972752984) (lf 16577847527) (lf 16577847527))) (node (node (lf 12013723795) (lf 3309929) (lf 135255768875116) (lf 12013723795)) (node (lf 31339638464533) (lf 138548666662936) (lf 31339638464533) (lf 31339638464533)) (node (lf 15101206733) (lf 16845438984) (lf 15101206733) (lf 15101206733)) (node (lf 16175194347) (lf 8560181037701221892104) (lf 16175194347) (lf 16175194347))) (node (node (lf 48929945329673) (lf 14362632278) (lf 48929945329673) (lf 48929945329673)) (node (lf 12953526455) (lf 139650191573046) (lf 12953526455) (lf 12953526455)) (node (lf 14564384969) (lf 10403086356) (lf 14564384969) (lf 14564384969)) (node (lf 16980549861) (lf 8781623034677966864398) (lf 16980549861) (lf 16980549861))) (node (node (lf 56628540203047) (lf 95668450738206) (lf 56628540203047) (lf 56628540203047)) (node (lf 12953575599) (lf 774704900767727644) (lf 12953575599) (lf 12953575599)) (node (lf 2089183) (lf 891809493645049904) (lf 2089183) (lf 2089183)) (node (lf 141304358887647) (lf 9076626836764408348708) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 9740205143286557491204) (lf 3359035) (lf 134152767569976) (lf 9740205143286557491204)) (node (lf 131403519221931) (lf 918841539252813888) (lf 131403519221931) (lf 131403519221931)) (node (lf 15772246155) (lf 8264961099116549947444) (lf 15772246155) (lf 15772246155)) (node (lf 16175145189) (lf 1130538762775740532) (lf 16175145189) (lf 16175145189))) (node (node (lf 99516339658901) (lf 3375481) (lf 8781695123058330501190) (lf 99516339658901)) (node (lf 9002857885867424759956) (lf 11677319198) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16443449555) (lf 698136016963354636) (lf 16443449555) (lf 16443449555)) (node (lf 62129856946281) (lf 8707538819708075819020) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 972878684850667656) (lf 17047249022) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1548467) (lf 131955086458956) (lf 1548467) (lf 1548467)) (node (lf 778267) (lf 891797948437413910) (lf 778267) (lf 778267)) (node (lf 140204310192311) (lf 127553281785876) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 12416589991) (lf 131954482479134) (lf 12416589991) (lf 12416589991)) (node (lf 141300197728433) (lf 7379562406379015110684) (lf 141300197728433) (lf 141300197728433)) (node (lf 1153045214564909264) (lf 1130517868027969592) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 1157564759124345056) (lf 96768163708966) (lf 1157564759124345056) (lf 1157564759124345056))))) (node (node (node (node (lf 1335431) (lf 3244301) (lf 9076770953051996094502) (lf 1335431)) (node (lf 1044936280432230536) (lf 1008900885470511148) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 98531217821732469624815622) (lf 864790088797028382) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1876069) (lf 16846274670) (lf 1876069) (lf 1876069))) (node (node (lf 42334217805837) (lf 3375437) (lf 1153056756886061112) (lf 42334217805837)) (node (lf 1369155863667154990) (lf 1135019264605519939) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 16040730827) (lf 7527172407557188288576) (lf 16040730827) (lf 16040730827)) (node (lf 139104396091627) (lf 1153003977105915912) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 100615582834835) (lf 3473791) (lf 8781713147352444665944) (lf 100615582834835)) (node (lf 101717107859607) (lf 138550008840236) (lf 101717107859607) (lf 101717107859607)) (node (lf 103367511405016791359471638) (lf 1130538755796418572) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 132507192074417) (lf 1153051256375050252) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 6509813789) (lf 1134990677303123992) (lf 6509813789) (lf 6509813789)) (node (lf 4094074925) (lf 864774695634059288) (lf 4094074925) (lf 4094074925)) (node (lf 1810525) (lf 1130533259848810532) (lf 1810525) (lf 1810525)) (node (lf 1693418338057388088) (lf 8560117995003019984918) (lf 1693418338057388088) (lf 1693418338057388088)))) (node (node (node (lf 11074084997) (lf 3162407) (lf 135251742343216) (lf 11074084997)) (node (lf 59926672416805) (lf 1135002774548742190) (lf 59926672416805) (lf 59926672416805)) (node (lf 57730333810761) (lf 8855247897879028072492) (lf 57730333810761) (lf 57730333810761)) (node (lf 7986815079) (lf 1130537660177088582) (lf 7986815079) (lf 7986815079))) (node (node (lf 9961448981879698046982) (lf 3490139) (lf 127557845188696) (lf 9961448981879698046982)) (node (lf 12282405043) (lf 85772107743256) (lf 12282405043) (lf 12282405043)) (node (lf 1071971074081079438) (lf 698134917183275016) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 9298240007368016167116) (lf 1153022668803866632) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 31337759301653) (lf 12080930868) (lf 31337759301653) (lf 31337759301653)) (node (lf 3825655861) (lf 117659824472116) (lf 3825655861) (lf 3825655861)) (node (lf 9076798001593970114710) (lf 1130531059349127182) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9445818463007429755056) (lf 7305739393590442262542) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1351717) (lf 918841536836894748) (lf 1351717) (lf 1351717)) (node (lf 1564735) (lf 7379562404179991855128) (lf 1564735) (lf 1564735)) (node (lf 16980353181) (lf 972868789379727398) (lf 16980353181) (lf 16980353181)) (node (lf 141304224653501) (lf 9076770944255903072278) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 11208302727) (lf 3244337) (lf 8781713125362212110384) (lf 11208302727)) (node (lf 8707709976289488486540) (lf 900819985864613942) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 972891882211819656) (lf 9372080991117006307372) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 16577781927) (lf 1130538760896692312) (lf 16577781927) (lf 16577781927))) (node (node (lf 29139004465171) (lf 3162479) (lf 17181868148) (lf 29139004465171)) (node (lf 64324987297813) (lf 95667980976156) (lf 64324987297813) (lf 64324987297813)) (node (lf 16175079633) (lf 1130517864806744072) (lf 16175079633) (lf 16175079633)) (node (lf 17114734831) (lf 8560226073697495678984) (lf 17114734831) (lf 17114734831))) (node (node (lf 5973155865) (lf 15033172035) (lf 5973155865) (lf 5973155865)) (node (lf 106115288703129) (lf 123158187999296) (lf 106115288703129) (lf 106115288703129)) (node (lf 119311441666201) (lf 1071941933398343700) (lf 119311441666201) (lf 119311441666201)) (node (lf 2023543) (lf 1153003977911222292) (lf 2023543) (lf 2023543))) (node (node (lf 10847144912192639614982) (lf 100066497314846) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 17114325167) (lf 1008892084880654364) (lf 17114325167) (lf 17114325167)) (node (lf 12986944728738600517712) (lf 1130522265537675312) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 9445881521099197104318) (lf 127554355527716) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 110511187370119) (lf 3506491) (lf 7969885253729721565240) (lf 110511187370119)) (node (lf 105015105872015) (lf 1080971125838446656) (lf 105015105872015) (lf 105015105872015)) (node (lf 12249052440094493458444) (lf 9298023803242437673012) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 7449976939) (lf 6051162634893771505672) (lf 7449976939) (lf 7449976939))) (node (node (lf 12147957909) (lf 3473785) (lf 8560262142076933308496) (lf 12147957909)) (node (lf 1499191) (lf 13422362654) (lf 1499191) (lf 1499191)) (node (lf 14832836757) (lf 1130493675819008012) (lf 14832836757) (lf 14832836757)) (node (lf 62129856913457) (lf 7969741114352389636108) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 253979) (lf 89620398456856) (lf 253979) (lf 253979)) (node (lf 1564851) (lf 131955757547606) (lf 1564851) (lf 1564851)) (node (lf 104576584825608356753915930) (lf 1044920335768289302) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1112522164304265398) (lf 8560262109091584475156) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 15637880999) (lf 139648916504606) (lf 15637880999) (lf 15637880999)) (node (lf 1153027620231151800) (lf 9298023790048298139676) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 106994141370981130044981282) (lf 1130537659237564472) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1157563658807279808) (lf 1153018272770555942) (lf 1157563658807279808) (lf 1157563658807279808)))))) (node (node (node (node (node (lf 90117) (lf 3350935) (lf 118758396592166) (lf 90117)) (node (lf 12416491657) (lf 878297596391964716) (lf 12416491657) (lf 12416491657)) (node (lf 614467) (lf 9371846795140289593372) (lf 614467) (lf 614467)) (node (lf 1876131) (lf 13288824902) (lf 1876131) (lf 1876131))) (node (node (lf 13490135177) (lf 3440961) (lf 9002983986652628320312) (lf 13490135177)) (node (lf 8781442908838841073806) (lf 963880277192015939) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 114912724082829) (lf 9298167918430513791028) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040943787) (lf 6789068426640514777096) (lf 16040943787) (lf 16040943787))) (node (node (lf 6641530511650192507012) (lf 3375485) (lf 1153040265822011472) (lf 6641530511650192507012)) (node (lf 65424633258023) (lf 16912449566) (lf 65424633258023) (lf 65424633258023)) (node (lf 134154915823764) (lf 16845471756) (lf 134154915823764) (lf 134154915823764)) (node (lf 13577312605488510992464) (lf 7305739392490930634764) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1946329101) (lf 783715955561054232) (lf 1946329101) (lf 1946329101)) (node (lf 1466523) (lf 139653010145376) (lf 1466523) (lf 1466523)) (node (lf 1810587) (lf 747687708499165220) (lf 1810587) (lf 1810587)) (node (lf 7986913337) (lf 7305658333195195957270) (lf 7986913337) (lf 7986913337)))) (node (node (node (lf 1335443) (lf 3277079) (lf 7969822198936891752496) (lf 1335443)) (node (lf 11745468587) (lf 1135014320024813612) (lf 11745468587) (lf 11745468587)) (node (lf 15503909063) (lf 918839882200645662) (lf 15503909063) (lf 15503909063)) (node (lf 7315693605) (lf 2097307) (lf 7315693605) (lf 7315693605))) (node (node (lf 95118293049477) (lf 3178833) (lf 130855172161606) (lf 95118293049477)) (node (lf 12953460911) (lf 1135024764781297750) (lf 12953460911) (lf 12953460911)) (node (lf 16040845521) (lf 8265105225299742343240) (lf 16040845521) (lf 16040845521)) (node (lf 130307900154029) (lf 7305658325498614562824) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 118209782145171) (lf 13087473688) (lf 1153055659521900632) (lf 118209782145171)) (node (lf 135802505322663) (lf 109962840309806) (lf 135802505322663) (lf 135802505322663)) (node (lf 119311441649815) (lf 747682759824424974) (lf 119311441649815) (lf 119311441649815)) (node (lf 132507057856721) (lf 1153003977508569102) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 6509797401) (lf 85766403506204) (lf 6509797401) (lf 6509797401)) (node (lf 8389107741) (lf 7379472332187444281368) (lf 8389107741) (lf 8389107741)) (node (lf 6241755165) (lf 1130538757407031332) (lf 6241755165) (lf 6241755165)) (node (lf 2072827) (lf 118757322850326) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1006706695) (lf 3326247) (lf 9076689893756261417008) (lf 1006706695)) (node (lf 90673421238057828838834188) (lf 918833285130903604) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 119311039013063) (lf 8265006130714777223212) (lf 119311039013063) (lf 119311039013063)) (node (lf 7986798663) (lf 1044949473161969744) (lf 7986798663) (lf 7986798663))) (node (node (lf 11745222795) (lf 3514795) (lf 17181638744) (lf 11745222795)) (node (lf 16308920467) (lf 100065759117336) (lf 16308920467) (lf 16308920467)) (node (lf 53331750395977) (lf 747682759421771784) (lf 53331750395977) (lf 53331750395977)) (node (lf 9298240007367613317292) (lf 129751499767816) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 31337759301641) (lf 13087801408) (lf 31337759301641) (lf 31337759301641)) (node (lf 4362543157) (lf 105565330604086) (lf 4362543157) (lf 4362543157)) (node (lf 5973401673) (lf 1107970730014720014) (lf 5973401673) (lf 5973401673)) (node (lf 16577880243) (lf 129751902421006) (lf 16577880243) (lf 16577880243))) (node (node (lf 12148121765) (lf 1134992876326379548) (lf 12148121765) (lf 12148121765)) (node (lf 4228309039) (lf 7527172385566955733016) (lf 4228309039) (lf 4228309039)) (node (lf 6376054815) (lf 1130534359494672422) (lf 6376054815) (lf 6376054815)) (node (lf 2089087) (lf 1153052356557783062) (lf 2089087) (lf 2089087)))) (node (node (node (lf 11208417415) (lf 3359031) (lf 9076897059339120836656) (lf 11208417415)) (node (lf 61026184060967) (lf 1080971125167358006) (lf 61026184060967) (lf 61026184060967)) (node (lf 1663051) (lf 9371765740242601426990) (lf 1663051) (lf 1663051)) (node (lf 7584161893) (lf 1108013062084804712) (lf 7584161893) (lf 7584161893))) (node (node (lf 86321931657363) (lf 3408241) (lf 8560262136579375169606) (lf 86321931657363)) (node (lf 103916265447573) (lf 112160655638556) (lf 103916265447573) (lf 103916265447573)) (node (lf 1080987069898653896) (lf 1071941932593037320) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 16040943791) (lf 8707836055084459556872) (lf 16040943791) (lf 16040943791))) (node (node (lf 119307280507017) (lf 16107724912) (lf 119307280507017) (lf 119307280507017)) (node (lf 499739) (lf 117661166649416) (lf 499739) (lf 499739)) (node (lf 1008925627905540248) (lf 747682760361295894) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 7986798679) (lf 1153018271562596372) (lf 7986798679) (lf 7986798679))) (node (node (lf 100617059360903) (lf 109962102112286) (lf 100617059360903) (lf 100617059360903)) (node (lf 4362543153) (lf 8264916049926136627228) (lf 4362543153) (lf 4362543153)) (node (lf 141302345474265) (lf 1098975076504469552) (lf 141302345474265) (lf 141302345474265)) (node (lf 141304358904033) (lf 8560262117887677497380) (lf 141304358904033) (lf 141304358904033))))) (node (node (node (node (lf 1106053) (lf 3547567) (lf 135251071254566) (lf 1106053)) (node (lf 15637881009) (lf 819749701120606252) (lf 15637881009) (lf 15637881009)) (node (lf 1728707) (lf 864785690750451742) (lf 1728707) (lf 1728707)) (node (lf 1892515) (lf 14496784472) (lf 1892515) (lf 1892515))) (node (node (lf 11476770955) (lf 3162439) (lf 9003056044246666379320) (lf 11476770955)) (node (lf 1450033) (lf 1144024267454660680) (lf 1450033) (lf 1450033)) (node (lf 130306960629901) (lf 9298023804341949300790) (lf 130306960629901) (lf 130306960629901)) (node (lf 68726792478797) (lf 1153002877594271752) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 47832447000599) (lf 3473789) (lf 9003074071839315427408) (lf 47832447000599)) (node (lf 93696104730989123407855638) (lf 100067101294636) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 65426915254343) (lf 972862741059141644) (lf 65426915254343) (lf 65426915254343)) (node (lf 13577312604388730732592) (lf 127552744914956) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 990895282651873428) (lf 878307490654584856) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 2056347) (lf 6346382606463792283672) (lf 2056347) (lf 2056347)) (node (lf 1826971) (lf 11007123492) (lf 1826971) (lf 1826971)) (node (lf 7852597337) (lf 7305703369191469744150) (lf 7852597337) (lf 7852597337)))) (node (node (node (lf 872488965) (lf 3490079) (lf 9002839867066505691184) (lf 872488965)) (node (lf 15772016811) (lf 819750794189783086) (lf 15772016811) (lf 15772016811)) (node (lf 1646665) (lf 1144037459110920222) (lf 1646665) (lf 1646665)) (node (lf 15638241445) (lf 972886381565771846) (lf 15638241445) (lf 15638241445))) (node (node (lf 774704907278172292) (lf 3424599) (lf 118761215164496) (lf 774704907278172292)) (node (lf 16174686381) (lf 1144037461594194016) (lf 16174686381) (lf 16174686381)) (node (lf 13624729743) (lf 9371954905720602493000) (lf 13624729743) (lf 13624729743)) (node (lf 139104396091597) (lf 8560081958509419560968) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 963870386017198226) (lf 1335326) (lf 9076897090125446414440) (lf 963870386017198226)) (node (lf 9076653869361651925142) (lf 131953073193006) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804653068487) (lf 10403037198) (lf 135804653068487) (lf 135804653068487)) (node (lf 141303419314385) (lf 7969741115451901263886) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 319523) (lf 783715955829489692) (lf 319523) (lf 319523)) (node (lf 16980123837) (lf 9297933715856727310360) (lf 16980123837) (lf 16980123837)) (node (lf 16980386013) (lf 1130504672680280102) (lf 16980386013) (lf 16980386013)) (node (lf 2072701) (lf 17181098006) (lf 2072701) (lf 2072701)))) (node (node (node (lf 2617368583) (lf 3457325) (lf 8707836077074692112432) (lf 2617368583)) (node (lf 130304007577741) (lf 1080962877555081268) (lf 130304007577741) (lf 130304007577741)) (node (lf 119310502125705) (lf 8265042159511796252716) (lf 119310502125705) (lf 119310502125705)) (node (lf 16577798375) (lf 1044953871208480856) (lf 16577798375) (lf 16577798375))) (node (node (lf 10134659219) (lf 3178857) (lf 17181769832) (lf 10134659219)) (node (lf 64325255864371) (lf 117657945423896) (lf 64325255864371) (lf 64325255864371)) (node (lf 1513271052884082760) (lf 828747552714588168) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 69826572574767) (lf 17180983304) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 3825410069) (lf 13691543628) (lf 3825410069) (lf 3825410069)) (node (lf 106115288719541) (lf 123157516910646) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510288921) (lf 747682760227078164) (lf 6510288921) (lf 6510288921)) (node (lf 13724936101522781798452) (lf 8560226076996030562318) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 125906229502117) (lf 94568939094046) (lf 125906229502117) (lf 125906229502117)) (node (lf 8523341871) (lf 8855355973274968883224) (lf 8523341871) (lf 8523341871)) (node (lf 17114603743) (lf 1130504673351368752) (lf 17114603743) (lf 17114603743)) (node (lf 14093884496544365527102) (lf 7969786163542802956324) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1122313) (lf 3506487) (lf 118759604551736) (lf 1122313)) (node (lf 61026049777679) (lf 900825483422752832) (lf 61026049777679) (lf 61026049777679)) (node (lf 13758980235) (lf 9371846805035894243374) (lf 13758980235) (lf 13758980235)) (node (lf 16175145191) (lf 140754334613612) (lf 16175145191) (lf 16175145191))) (node (node (lf 10537312403) (lf 3178869) (lf 9076770970644182138950) (lf 10537312403)) (node (lf 134702322458773) (lf 138548935098396) (lf 134702322458773) (lf 134702322458773)) (node (lf 16309215443) (lf 1107970729612066824) (lf 16309215443) (lf 16309215443)) (node (lf 17114718383) (lf 1153049057083326472) (lf 17114718383) (lf 17114718383))) (node (node (lf 119309428007049) (lf 16913031292) (lf 119309428007049) (lf 119309428007049)) (node (lf 417835) (lf 139651399532616) (lf 417835) (lf 417835)) (node (lf 761883) (lf 1130504671606538262) (lf 761883) (lf 761883)) (node (lf 140204310421687) (lf 108861583835156) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 12416508069) (lf 123156241842206) (lf 12416508069) (lf 12416508069)) (node (lf 141300197744817) (lf 7527055294175667142684) (lf 141300197744817) (lf 141300197744817)) (node (lf 1013431976714764496) (lf 12349300792) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 141304224686273) (lf 9003074047650059616292) (lf 141304224686273) (lf 141304224686273))))) (node (node (node (node (lf 1597573) (lf 3293449) (lf 8560262118987189125158) (lf 1597573)) (node (lf 1044936280432230564) (lf 918828892922937388) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 12027736550504451858498) (lf 864786790262095902) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1990851) (lf 15838961772) (lf 1990851) (lf 1990851))) (node (node (lf 7453250302387237781643) (lf 3424585) (lf 1153052358839484472) (lf 7453250302387237781643)) (node (lf 62126769446957) (lf 1080976068271767619) (lf 62126769446957) (lf 62126769446957)) (node (lf 1062970472097464460) (lf 8855401025763917086774) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 68727060930605) (lf 7305586267904576503816) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 47832447049751) (lf 3383707) (lf 9003056061838852423768) (lf 47832447049751)) (node (lf 135802102669491) (lf 117659287601196) (lf 135802102669491) (lf 135802102669491)) (node (lf 103367511432038939215151174) (lf 1130533258238197772) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 132507192107185) (lf 8707836057283482812428) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 86441664369572064459407374) (lf 1080953530968047640) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4362575917) (lf 8264843990133075312664) (lf 4362575917) (lf 4362575917)) (node (lf 2056395) (lf 972867689868099620) (lf 2056395) (lf 2056395)) (node (lf 1693418338862825560) (lf 7305739397988488773654) (lf 1693418338862825560) (lf 1693418338862825560)))) (node (node (node (lf 2483200005) (lf 3260709) (lf 118759067680816) (lf 2483200005)) (node (lf 26941055131685) (lf 918841538044854318) (lf 26941055131685) (lf 26941055131685)) (node (lf 57730333745223) (lf 9371729710346070769708) (lf 57730333745223) (lf 57730333745223)) (node (lf 1099008067021611172) (lf 1130533262130511942) (lf 1099008067021611172) (lf 1099008067021611172))) (node (node (lf 7527046286980775231620) (lf 3391835) (lf 134154378182736) (lf 7527046286980775231620)) (node (lf 1466419) (lf 1144046255204073539) (lf 1466419) (lf 1466419)) (node (lf 16040845455) (lf 9372081019704308629600) (lf 16040845455) (lf 16040845455)) (node (lf 139104127590573) (lf 7674674271766769500168) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1253401) (lf 13087637548) (lf 9076897093423981297774) (lf 1253401)) (node (lf 1515577) (lf 105565196386356) (lf 1515577) (lf 1515577)) (node (lf 9076798002144061571222) (lf 1130517865209397262) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9445818464107210014896) (lf 7969786151448175050766) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1368227) (lf 878307490923020316) (lf 1368227) (lf 1368227)) (node (lf 12684992669) (lf 7084369463003828371480) (lf 12684992669) (lf 12684992669)) (node (lf 1810589) (lf 1130512369261789222) (lf 1810589) (lf 1810589)) (node (lf 14020088513050138345532) (lf 8707800033984021921814) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 4765048839) (lf 3457327) (lf 1153040263674527792) (lf 4765048839)) (node (lf 6936768500368374268044) (lf 1144013272338382900) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 128107132035209) (lf 8855355984270085161004) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040911047) (lf 1130534362850115672) (lf 16040911047) (lf 16040911047))) (node (node (lf 14161207443) (lf 3342697) (lf 17181802604) (lf 14161207443)) (node (lf 64325255864357) (lf 139648178307096) (lf 64325255864357) (lf 64325255864357)) (node (lf 16174948557) (lf 891797947497889800) (lf 16174948557) (lf 16174948557)) (node (lf 132507192090799) (lf 8707754990291166740488) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 48932092846101) (lf 14362001475) (lf 48932092846101) (lf 48932092846101)) (node (lf 106115288719513) (lf 109964048269376) (lf 106115288719513) (lf 106115288719513)) (node (lf 14564384921) (lf 16845537300) (lf 14564384921) (lf 14564384921)) (node (lf 16980549813) (lf 8707908115977032499214) (lf 16980549813) (lf 16980549813))) (node (node (lf 10846928735012479320070) (lf 107214061027358) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 17114341567) (lf 783712100156686364) (lf 17114341567) (lf 17114341567)) (node (lf 1843297) (lf 1130512369932877872) (lf 1843297) (lf 1843297)) (node (lf 141304358887615) (lf 108862657576996) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1188989885655097350) (lf 3391803) (lf 135252279214136) (lf 1188989885655097350)) (node (lf 131403519221927) (lf 963875879145463872) (lf 131403519221927) (lf 131403519221927)) (node (lf 1679437) (lf 7379562419573154644020) (lf 1679437) (lf 1679437)) (node (lf 15638241481) (lf 140754334679156) (lf 15638241481) (lf 15638241481))) (node (node (lf 10537345173) (lf 3408249) (lf 9076843028238220197958) (lf 10537345173)) (node (lf 9002839869819446395028) (lf 12080021534) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14564352149) (lf 698139315498287116) (lf 14564352149) (lf 14564352149)) (node (lf 62129856946257) (lf 7969732107153134878732) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 972878684850651272) (lf 734172511369134104) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1548459) (lf 138552156323916) (lf 1548459) (lf 1548459)) (node (lf 680011) (lf 1130512368188047382) (lf 680011) (lf 680011)) (node (lf 1144050111280365782) (lf 17181081620) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 11879637129) (lf 138549404860446) (lf 11879637129) (lf 11879637129)) (node (lf 141300197695665) (lf 7527136358968959959068) (lf 141300197695665) (lf 141300197695665)) (node (lf 1153045214430691536) (lf 1130522266074546232) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 1157564759124345024) (lf 7969786164642314584102) (lf 1157564759124345024) (lf 1157564759124345024))))) (node (node (node (node (lf 1597575) (lf 3162383) (lf 9076843010646034153510) (lf 1597575)) (node (lf 1044936280432214152) (lf 1080958479508570156) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 12027736550504384708614) (lf 918833285130780702) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7315726437) (lf 16375832692) (lf 7315726437) (lf 7315726437))) (node (node (lf 9887797121270128132100) (lf 3391821) (lf 114362497499206) (lf 9887797121270128132100)) (node (lf 1369155863667154988) (lf 1135019269370642508) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 14027415695) (lf 9298059838636526469184) (lf 14027415695) (lf 14027415695)) (node (lf 132507057873101) (lf 90169080578056) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 118207768879251) (lf 3506559) (lf 9003074076237361938520) (lf 118207768879251)) (node (lf 135802102669479) (lf 139649520484396) (lf 135802102669479) (lf 135802102669479)) (node (lf 103367511432038939215052822) (lf 140747891376140) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 141303419363537) (lf 1153052355886694412) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 4362330137) (lf 1135014318682636312) (lf 4362330137) (lf 4362330137)) (node (lf 4094074909) (lf 900803493189894168) (lf 4094074909) (lf 4094074909)) (node (lf 6510321741) (lf 1071946881670430756) (lf 6510321741) (lf 6510321741)) (node (lf 1693417238545760312) (lf 9076626829067826954262) (lf 1693417238545760312) (lf 1693417238545760312)))) (node (node (node (lf 10000375941) (lf 3211559) (lf 17181311024) (lf 10000375941)) (node (lf 59926672416781) (lf 1144009973803499566) (lf 59926672416781) (lf 59926672416781)) (node (lf 48933703852041) (lf 9297969755648862617644) (lf 48933703852041) (lf 48933703852041)) (node (lf 7047274567) (lf 1107994370387132486) (lf 7047274567) (lf 7047274567))) (node (node (lf 1215988393071165446) (lf 3318163) (lf 129756868477016) (lf 1215988393071165446)) (node (lf 12148170899) (lf 10200793112) (lf 12148170899) (lf 12148170899)) (node (lf 1071978771065159822) (lf 698136016694919176) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 9298240007368016167084) (lf 108860778528776) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 48929945346069) (lf 12080144436) (lf 48929945346069) (lf 48929945346069)) (node (lf 35737953558553) (lf 123157382692916) (lf 35737953558553) (lf 35737953558553)) (node (lf 1777753) (lf 1071941932995690510) (lf 1777753) (lf 1777753)) (node (lf 1990771) (lf 108861181181966) (lf 1990771) (lf 1990771))) (node (node (lf 10773132750418740527108) (lf 963856087936163868) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 4362592311) (lf 7527136356769936703512) (lf 4362592311) (lf 4362592311)) (node (lf 6510338135) (lf 1130522264866586662) (lf 6510338135) (lf 6510338135)) (node (lf 9445872513900345131228) (lf 1153040261929697302) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 13355786375) (lf 3309873) (lf 9003074054247129382960) (lf 13355786375)) (node (lf 8707709976289488437388) (lf 963870381587324982) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1044949476249747592) (lf 7084360467899201519662) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 15503777959) (lf 140751984590875) (lf 15503777959) (lf 15503777959))) (node (node (lf 29139004497941) (lf 3244399) (lf 17181884534) (lf 29139004497941)) (node (lf 93091568025198314593337380) (lf 98966515908636) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 123709085556937) (lf 972862740790706184) (lf 123709085556937) (lf 123709085556937)) (node (lf 140203907735727) (lf 8707800026287440527368) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 48932092846089) (lf 15033983072) (lf 48932092846089) (lf 48932092846089)) (node (lf 12416622745) (lf 131954281152576) (lf 12416622745) (lf 12416622745)) (node (lf 15101272265) (lf 1098963531162615828) (lf 15101272265) (lf 15101272265)) (node (lf 8523800691) (lf 9002749779680795328532) (lf 8523800691) (lf 8523800691))) (node (node (lf 12282355879) (lf 107214597963806) (lf 12282355879) (lf 12282355879)) (node (lf 1144019871287656622) (lf 1134992876326076444) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 123710025179345) (lf 1044931880975925296) (lf 123710025179345) (lf 123710025179345)) (node (lf 9408965512754617893054) (lf 129753378816036) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 13490004103) (lf 3522875) (lf 9076689898154307928120) (lf 13490004103)) (node (lf 131404458746023) (lf 1135014321366990912) (lf 131404458746023) (lf 131404458746023)) (node (lf 12249124497688531386380) (lf 9371810779537410097204) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 109412288176133265261412394) (lf 6493884492663606050824) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 99516339626117) (lf 3506553) (lf 8707836094666878156880) (lf 99516339626117)) (node (lf 31339772796967) (lf 13690830878) (lf 31339772796967) (lf 31339772796967)) (node (lf 16443449493) (lf 747682759690207244) (lf 16443449493) (lf 16443449493)) (node (lf 62129856716849) (lf 96766418878476) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1286299) (lf 83567380250648) (lf 1286299) (lf 1286299)) (node (lf 1564843) (lf 138552827412566) (lf 1564843) (lf 1564843)) (node (lf 1827037) (lf 1130531059885998102) (lf 1827037) (lf 1827037)) (node (lf 1144050110474928310) (lf 1153052356423565332) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 15637733513) (lf 139646432993310) (lf 15637733513) (lf 15637733513)) (node (lf 1153027620231151792) (lf 7527172387765978988572) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1892581) (lf 1107986671322202139) (lf 1892581) (lf 1892581)) (node (lf 3162371) (lf 7969822193439333613606) (lf 3162371) (lf 3162371)))))) (node (node (node (node (node (lf 155653) (lf 3449251) (lf 127554489745446) (lf 155653)) (node (lf 15637880997) (lf 810742501865848876) (lf 15637880997) (lf 15637880997)) (node (lf 680003) (lf 9298167905236374257692) (lf 680003) (lf 680003)) (node (lf 1925351) (lf 16845946950) (lf 1925351) (lf 1925351))) (node (node (lf 900803497552822404) (lf 3473729) (lf 9076770962947600744504) (lf 900803497552822404)) (node (lf 8781505959783715651726) (lf 1080973874818842696) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 130306960662733) (lf 9298239976024551850036) (lf 130306960662733) (lf 130306960662733)) (node (lf 9224444023324234301610) (lf 81372987424776) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1237015) (lf 3391869) (lf 8707908152260916215888) (lf 1237015)) (node (lf 65424633159703) (lf 17046683678) (lf 65424633159703) (lf 65424633159703)) (node (lf 134155184259220) (lf 891797947766325260) (lf 134155184259220) (lf 134155184259220)) (node (lf 13577312605488510992432) (lf 8707691942095406694412) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 85837127663780156267462668) (lf 810737553325326360) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 2056371) (lf 138554572243056) (lf 2056371) (lf 2056371)) (node (lf 1827027) (lf 1130494776941264932) (lf 1827027) (lf 1827027)) (node (lf 7986815065) (lf 7969741119849947774998) (lf 7986815065) (lf 7986815065)))) (node (node (node (lf 1597587) (lf 3391773) (lf 8560118009296671146032) (lf 1597587)) (node (lf 11611234443) (lf 1144008874291871788) (lf 11611234443) (lf 11611234443)) (node (lf 14430036103) (lf 1008911876090232862) (lf 14430036103) (lf 14430036103)) (node (lf 7852564517) (lf 2097403) (lf 7852564517) (lf 7852564517))) (node (node (lf 112710479093893) (lf 3244369) (lf 134153707094086) (lf 112710479093893)) (node (lf 16174686383) (lf 1135024762163740739) (lf 16174686383) (lf 16174686383)) (node (lf 14966988943) (lf 8855401035659521736776) (lf 14966988943) (lf 14966988943)) (node (lf 139104396091621) (lf 1153012773199069192) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 118209782145159) (lf 10940022812) (lf 1153056759033544792) (lf 118209782145159)) (node (lf 135801968320663) (lf 112161863598126) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804250415255) (lf 1130494775464869902) (lf 135804250415255) (lf 135804250415255)) (node (lf 141303419347153) (lf 6789140487533087719438) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 6510092317) (lf 107212852936732) (lf 6510092317) (lf 6510092317)) (node (lf 12953559221) (lf 7527046284777389129752) (lf 12953559221) (lf 12953559221)) (node (lf 8389369885) (lf 140748495478820) (lf 8389369885) (lf 8389369885)) (node (lf 2089211) (lf 127553416003606) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1543577607) (lf 3375405) (lf 8707800048277673082928) (lf 1543577607)) (node (lf 130303739125925) (lf 963869287243235380) (lf 130303739125925) (lf 130303739125925)) (node (lf 128107132035271) (lf 8855301941074556616748) (lf 128107132035271) (lf 128107132035271)) (node (lf 7986798631) (lf 1130534362313244752) (lf 7986798631) (lf 7986798631))) (node (node (lf 11745222791) (lf 3162467) (lf 129757942218856) (lf 11745222791)) (node (lf 8929043885775664726162) (lf 105563317338136) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 62127843418185) (lf 1130494775062216712) (lf 62127843418185) (lf 62127843418185)) (node (lf 1957999) (lf 130851011411976) (lf 1957999) (lf 1957999))) (node (node (lf 48929945346057) (lf 13423108168) (lf 48929945346057) (lf 48929945346057)) (node (lf 3825639449) (lf 109963377180726) (lf 3825639449) (lf 3825639449)) (node (lf 48934106505241) (lf 1130538755930636302) (lf 48934106505241) (lf 48934106505241)) (node (lf 9224480056519836713138) (lf 130851414065166) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 11611185285) (lf 1135014318951071772) (lf 11611185285) (lf 11611185285)) (node (lf 4228309023) (lf 8265042148516679974936) (lf 4228309023) (lf 4228309023)) (node (lf 8523603999) (lf 1130537658029604902) (lf 8523603999) (lf 8523603999)) (node (lf 14093884496544902529118) (lf 1153056754604359702) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 13355901063) (lf 3408183) (lf 1153055656837546032) (lf 13355901063)) (node (lf 61026184060943) (lf 1135007172595253302) (lf 61026184060943) (lf 61026184060943)) (node (lf 7181279307) (lf 8265042160611307880494) (lf 7181279307) (lf 7181279307)) (node (lf 7584161865) (lf 1130538761970434152) (lf 7584161865) (lf 7584161865))) (node (node (lf 99516071190675) (lf 3441009) (lf 8707836089169320017990) (lf 99516071190675)) (node (lf 101716973625493) (lf 117658213859356) (lf 101716973625493) (lf 101716973625493)) (node (lf 1761491) (lf 1130534357481406472) (lf 1761491) (lf 1761491)) (node (lf 17114718439) (lf 1153040260990173192) (lf 17114718439) (lf 17114718439))) (node (node (lf 101715094446217) (lf 16912449571) (lf 101715094446217) (lf 101715094446217)) (node (lf 1007677) (lf 123158724870216) (lf 1007677) (lf 1007677)) (node (lf 778333) (lf 1130494776001740822) (lf 778333) (lf 778333)) (node (lf 7986667575) (lf 7674674278363839266836) (lf 7986667575) (lf 7986667575))) (node (node (lf 127005875364007) (lf 109955995164702) (lf 127005875364007) (lf 127005875364007)) (node (lf 11806208975238779568176) (lf 6641611578635998052380) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 141302345474257) (lf 1130537658700693552) (lf 141302345474257) (lf 141302345474257)) (node (lf 141304358904001) (lf 8707836070477622345764) (lf 141304358904001) (lf 141304358904001))))) (node (node (node (node (lf 1138821) (lf 3178761) (lf 17181229094) (lf 1138821)) (node (lf 15637815433) (lf 878307491996762156) (lf 15637815433) (lf 15637815433)) (node (lf 1630279) (lf 1008900880973791262) (lf 1630279) (lf 1630279)) (node (lf 1990891) (lf 16846094424) (lf 1990891) (lf 1990891))) (node (node (lf 13624254603) (lf 3227975) (lf 9076843020541638803512) (lf 13624254603)) (node (lf 35737416622125) (lf 1144024264971190339) (lf 35737416622125) (lf 35737416622125)) (node (lf 1062970472298815690) (lf 7896107283534492270646) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 59930564993069) (lf 6124994647185017716744) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 30238650327059) (lf 3506557) (lf 9076870055333542608976) (lf 30238650327059)) (node (lf 93696104703966975552176150) (lf 105564659515436) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 48934106488855) (lf 1044920335097200652) (lf 48934106488855) (lf 48934106488855)) (node (lf 132507192107241) (lf 134149814779916) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 990895282651873420) (lf 918817891968114712) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 9224227824150015983770) (lf 6420169582758764707864) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1728715) (lf 16845668388) (lf 1728715) (lf 1728715)) (node (lf 7852597305) (lf 7969786155846221561878) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 1409359877) (lf 3178789) (lf 9076626843361478115376) (lf 1409359877)) (node (lf 15771984011) (lf 864786796906020910) (lf 15771984011) (lf 15771984011)) (node (lf 48933703852103) (lf 7084333445201925619756) (lf 48933703852103) (lf 48933703852103)) (node (lf 16443613413) (lf 1130522267014070342) (lf 16443613413) (lf 16443613413))) (node (node (lf 918820095354028164) (lf 3490135) (lf 127557308317776) (lf 918820095354028164)) (node (lf 132504104607917) (lf 1135039058432458864) (lf 132504104607917) (lf 132504104607917)) (node (lf 16040681615) (lf 9372081006510169096264) (lf 16040681615) (lf 16040681615)) (node (lf 139104396091565) (lf 1153018270757289992) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 7896026202252887867526) (lf 548894) (lf 1153056760107286632) (lf 7896026202252887867526)) (node (lf 9076626847213796245654) (lf 138550143057966) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804116066455) (lf 16845488142) (lf 135804116066455) (lf 135804116066455)) (node (lf 141303419314353) (lf 1153012773601722382) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 352291) (lf 878297595318222876) (lf 352291) (lf 352291)) (node (lf 12685058221) (lf 6715398552731947221016) (lf 12685058221) (lf 12685058221)) (node (lf 15101304989) (lf 11141341222) (lf 15101304989) (lf 15101304989)) (node (lf 14020088513050675347548) (lf 7969885235038023893014) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 4764852231) (lf 3506477) (lf 8781623053369664536624) (lf 4764852231)) (node (lf 103915460010125) (lf 1080971125033140276) (lf 103915460010125) (lf 103915460010125)) (node (lf 128106595147913) (lf 8855337969871575646252) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638257863) (lf 1130531064315183192) (lf 15638257863) (lf 15638257863))) (node (node (lf 12013707411) (lf 3211625) (lf 130857722298476) (lf 12013707411)) (node (lf 29140480991253) (lf 123155503644696) (lf 29140480991253) (lf 29140480991253)) (node (lf 1513271053890756680) (lf 1130504670667014152) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 13503584177088541573222) (lf 7674737322161552801800) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 5972893717) (lf 13690830915) (lf 5972893717) (lf 5972893717)) (node (lf 12416639157) (lf 131953610063926) (lf 12416639157) (lf 12416639157)) (node (lf 5973286937) (lf 792718756500865044) (lf 5973286937) (lf 5973286937)) (node (lf 16980549875) (lf 8707800029585975410702) (lf 16980549875) (lf 16980549875))) (node (node (lf 8412526040113556504708) (lf 94562496643102) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8523341855) (lf 9298077831044803428376) (lf 8523341855) (lf 8523341855)) (node (lf 1827031) (lf 11812429872) (lf 1827031) (lf 1827031)) (node (lf 115457101795695841518534718) (lf 9002803831672416895012) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1188963496369373188) (lf 3522871) (lf 127555697705016) (lf 1188963496369373188)) (node (lf 91277957943850287122169894) (lf 900827140743299136) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1925323) (lf 9372026949020989390894) (lf 1925323) (lf 1925323)) (node (lf 15638257865) (lf 1130537662861443182) (lf 15638257865) (lf 15638257865))) (node (node (lf 12147925139) (lf 3277173) (lf 1153040265150922822) (lf 12147925139)) (node (lf 6936804533563976614036) (lf 139648446742556) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14430134419) (lf 1130538755527983112) (lf 14430134419) (lf 14430134419)) (node (lf 9372026984762366017710) (lf 8707502790911056789516) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 972861642219094152) (lf 17046986878) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 94905178124558540946620442) (lf 117661435084876) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 778323) (lf 10403102742) (lf 778323) (lf 778323)) (node (lf 140204310323415) (lf 114359142055956) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 11208532105) (lf 123158389325854) (lf 11208532105) (lf 11208532105)) (node (lf 106115557171377) (lf 7379508363183486566428) (lf 106115557171377) (lf 106115557171377)) (node (lf 1153045214564942040) (lf 16845832248) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 141304224555201) (lf 1153055656032239652) (lf 141304224555201) (lf 141304224555201))))) (node (node (node (node (lf 1138823) (lf 3326217) (lf 8707836071577133973542) (lf 1138823)) (node (lf 1044931881714614408) (lf 918841537910636588) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 12027664485213765386246) (lf 1008901980485435422) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1990819) (lf 16846258284) (lf 1990819) (lf 1990819))) (node (node (lf 1155085) (lf 3457353) (lf 9076897063737167347768) (lf 1155085)) (node (lf 11216124835161333678124) (lf 1080976073842098252) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1062970472298815628) (lf 9371909859828724056118) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 62129722466349) (lf 7674521149379438624776) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 84022336846697872777953286) (lf 3408255) (lf 9076843038133824847960) (lf 84022336846697872777953286)) (node (lf 105015777091751) (lf 123156845821996) (lf 105015777091751) (lf 105015777091751)) (node (lf 103366625961301253300994070) (lf 1071941932861472780) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 141303419363561) (lf 9076770938758344933388) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 2080612377) (lf 1080947480969371672) (lf 2080612377) (lf 2080612377)) (node (lf 4362575901) (lf 8855139800492854706200) (lf 4362575901) (lf 4362575901)) (node (lf 1663131) (lf 1044925283906158628) (lf 1663131) (lf 1663131)) (node (lf 1693418338862825528) (lf 7674674279463350894614) (lf 1693418338862825528) (lf 1693418338862825528)))) (node (node (node (lf 9463472261) (lf 3309861) (lf 127555160834096) (lf 9463472261)) (node (lf 24741897609229) (lf 1008901984982138926) (lf 24741897609229) (lf 24741897609229)) (node (lf 48933166964745) (lf 7084360466799689891884) (lf 48933166964745) (lf 48933166964745)) (node (lf 1892455) (lf 1071965573368102982) (lf 1892455) (lf 1892455))) (node (node (lf 918828892453707908) (lf 3440987) (lf 135253889826896) (lf 918828892453707908)) (node (lf 3691421747) (lf 1144052854756982908) (lf 3691421747) (lf 3691421747)) (node (lf 1071978771065159878) (lf 9372081028500401651824) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 130307497500845) (lf 7969822176946659196936) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1677910037) (lf 11678277678) (lf 1153056760509939822) (lf 1677910037)) (node (lf 35737953558581) (lf 109963242962996) (lf 35737953558581) (lf 35737953558581)) (node (lf 9076770979996205891734) (lf 972862741193359374) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8892402629997261095088) (lf 9076590795872761413646) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1400995) (lf 900805692213452828) (lf 1400995) (lf 1400995)) (node (lf 16980091053) (lf 7896026202248525037592) (lf 16980091053) (lf 16980091053)) (node (lf 16980353229) (lf 936839992360697894) (lf 16980353229) (lf 16980353229)) (node (lf 114852565098911132447113276) (lf 1153035863883120662) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 9597689991) (lf 3178801) (lf 9076843016143592292400) (lf 9597689991)) (node (lf 8707709976289488486564) (lf 1144013269854871604) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 128107668906121) (lf 9371864818334892130348) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040911015) (lf 1130537661385048152) (lf 16040911015) (lf 16040911015))) (node (node (lf 7748434236364146507923) (lf 3359083) (lf 135255903092846) (lf 7748434236364146507923)) (node (lf 64325255864341) (lf 10469228572) (lf 64325255864341) (lf 64325255864341)) (node (lf 15101206729) (lf 1130512367248523272) (lf 15101206729) (lf 15101206729)) (node (lf 16175194343) (lf 1153030365385375752) (lf 16175194343) (lf 16175194343))) (node (node (lf 3825410057) (lf 14362894422) (lf 3825410057) (lf 3825410057)) (node (lf 12416639129) (lf 112163071557696) (lf 12416639129) (lf 12416639129)) (node (lf 123709622509769) (lf 1044920335634071572) (lf 123709622509769) (lf 123709622509769)) (node (lf 16443547829) (lf 1153052356020912142) (lf 16443547829) (lf 16443547829))) (node (node (lf 10847144912193109418018) (lf 98966985670686) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 12819292335) (lf 900805692213149724) (lf 12819292335) (lf 12819292335)) (node (lf 6510321745) (lf 1130517867491098672) (lf 6510321745) (lf 6510321745)) (node (lf 9445881521099734106334) (lf 114360215797796) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1188989885655097348) (lf 3440955) (lf 17181376568) (lf 1188989885655097348)) (node (lf 131403519221903) (lf 1008913531800387648) (lf 131403519221903) (lf 131403519221903)) (node (lf 59928820162573) (lf 7527136372163099492404) (lf 59928820162573) (lf 59928820162573)) (node (lf 16175145161) (lf 140753998405750) (lf 16175145161) (lf 16175145161))) (node (node (lf 99516071190661) (lf 3424633) (lf 1153049061244076102) (lf 99516071190661)) (node (lf 9002857884217955877012) (lf 12214255646) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16443400341) (lf 698140415009931276) (lf 16443400341) (lf 16443400341)) (node (lf 62129856946225) (lf 9002749775282748817420) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1269787) (lf 702645109250031640) (lf 1269787) (lf 1269787)) (node (lf 1548443) (lf 139651667968076) (lf 1548443) (lf 1548443)) (node (lf 1007691) (lf 936833944711200790) (lf 1007691) (lf 1007691)) (node (lf 1144050111280365750) (lf 7674737328758622568468) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 15637815463) (lf 138546787147806) (lf 15637815463) (lf 15637815463)) (node (lf 869299194305118384) (lf 8265006121918684200988) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 843877) (lf 1130531062167699512) (lf 843877) (lf 843877)) (node (lf 1157564759124213952) (lf 9002803832771928522790) (lf 1157564759124213952) (lf 1157564759124213952))))) (node (node (node (node (lf 1204363) (lf 3244303) (lf 1153052357631524902) (lf 1204363)) (node (lf 1400875) (lf 1080971124496269356) (lf 1400875) (lf 1400875)) (node (lf 14430052551) (lf 1135006070465789982) (lf 14430052551) (lf 14430052551)) (node (lf 7852597349) (lf 16846323828) (lf 7852597349) (lf 7852597349))) (node (node (lf 95118293049483) (lf 3440973) (lf 118760544075846) (lf 95118293049483)) (node (lf 11879702701) (lf 1144026463994478659) (lf 11879702701) (lf 11879702701)) (node (lf 14966988999) (lf 9371846814931498893376) (lf 14966988999) (lf 14966988999)) (node (lf 132507057873069) (lf 1153011673687425032) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 100615582834823) (lf 3539327) (lf 1153051261475323992) (lf 100615582834823)) (node (lf 135802102669463) (lf 98967723868206) (lf 135802102669463) (lf 135802102669463)) (node (lf 119311441748167) (lf 698140415144149006) (lf 119311441748167) (lf 119311441748167)) (node (lf 141303419363505) (lf 1153056753933271052) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 6509813785) (lf 1144003925751349272) (lf 6509813785) (lf 6509813785)) (node (lf 8389107765) (lf 1008889885857398808) (lf 8389107765) (lf 8389107765)) (node (lf 8389402717) (lf 1130534359360454692) (lf 8389402717) (lf 8389402717)) (node (lf 1024123) (lf 1153022669743390742) (lf 1024123) (lf 1024123)))) (node (node (node (lf 11074117765) (lf 3227943) (lf 7674737344151785357360) (lf 11074117765)) (node (lf 59926403915789) (lf 819754099167117364) (lf 59926403915789) (lf 59926403915789)) (node (lf 57729796874249) (lf 7527091331768779194412) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047274535) (lf 1130538759688732742) (lf 7047274535) (lf 7047274535))) (node (node (lf 1215997189164187654) (lf 3375457) (lf 130856380121176) (lf 1215997189164187654)) (node (lf 16308936883) (lf 94568200896536) (lf 16308936883) (lf 16308936883)) (node (lf 1071978771065127054) (lf 698139315229851656) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 8855504637150434525356) (lf 114358336749576) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1677910025) (lf 12215148598) (lf 1677910025) (lf 1677910025)) (node (lf 4362543159) (lf 131953475846196) (lf 4362543159) (lf 4362543159)) (node (lf 53332287348809) (lf 1130534357884059662) (lf 53332287348809) (lf 53332287348809)) (node (lf 16577896691) (lf 114358739402766) (lf 16577896691) (lf 16577896691))) (node (node (lf 10773348927599370608674) (lf 1008913529384468508) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 4362592303) (lf 8265006119719660945432) (lf 4362592303) (lf 4362592303)) (node (lf 8523620447) (lf 1044926383417786406) (lf 8523620447) (lf 8523620447)) (node (lf 9445872513900345000124) (lf 8707908120375079010326) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 10134610055) (lf 3375413) (lf 1153051258790969392) (lf 10134610055)) (node (lf 1433647) (lf 963877534855512118) (lf 1433647) (lf 1433647)) (node (lf 1044953874296258696) (lf 7379517380278345973806) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 9076870068535266164902) (lf 1071984265065775208) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10182836931263069331474) (lf 3285391) (lf 7969930297422576746566) (lf 10182836931263069331474)) (node (lf 93091568025198314593337364) (lf 100066027552796) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 132505178579145) (lf 1130522262853320712) (lf 132505178579145) (lf 132505178579145)) (node (lf 16175194287) (lf 8781587002582412951560) (lf 16175194287) (lf 16175194287))) (node (node (lf 84122774184073) (lf 16107044899) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953526425) (lf 138551351017536) (lf 12953526425) (lf 12953526425)) (node (lf 15101272217) (lf 1130538756333289492) (lf 15101272217) (lf 15101272217)) (node (lf 7986896983) (lf 1153011674492731412) (lf 7986896983) (lf 7986896983))) (node (node (lf 11745419399) (lf 105564055535646) (lf 11745419399) (lf 11745419399)) (node (lf 1581121) (lf 7084324429206577840156) (lf 1581121) (lf 1581121)) (node (lf 141302345490649) (lf 1130531061630828592) (lf 141302345490649) (lf 141302345490649)) (node (lf 141304359002353) (lf 130852890460196) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 10268778629) (lf 3350935) (lf 8707800052675719594040) (lf 10268778629)) (node (lf 131403384938639) (lf 1144021520621748288) (lf 131403384938639) (lf 131403384938639)) (node (lf 100344827939109294114947084) (lf 8265042163909842763828) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040960235) (lf 7969624018563054534664) (lf 16040960235) (lf 16040960235))) (node (node (lf 10537312389) (lf 3539321) (lf 8781623070961850581072) (lf 10537312389)) (node (lf 31339772698647) (lf 14362001438) (lf 31339772698647) (lf 31339772698647)) (node (lf 134155184308434) (lf 792718755963994124) (lf 134155184308434) (lf 134155184308434)) (node (lf 62129722695729) (lf 7674638245168773726220) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1269907) (lf 107212584501272) (lf 1269907) (lf 1269907)) (node (lf 1564827) (lf 139652339056726) (lf 1564827) (lf 1564827)) (node (lf 1810643) (lf 1071941933532561430) (lf 1810643) (lf 1810643)) (node (lf 9372058511608756486326) (lf 1153055654958497812) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 12416589989) (lf 139651063988254) (lf 12416589989) (lf 12416589989)) (node (lf 1153027620231119024) (lf 8265042150715703230492) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1925349) (lf 1130538758749208632) (lf 1925349) (lf 1925349)) (node (lf 3187075) (lf 9076626837863919976486) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 90119) (lf 3482023) (lf 129753513033766) (lf 90119)) (node (lf 15637717129) (lf 810742495423397932) (lf 15637717129) (lf 15637717129)) (node (lf 1630403) (lf 783720896249823262) (lf 1630403) (lf 1630403)) (node (lf 1990887) (lf 13959913552) (lf 1990887) (lf 1990887))) (node (node (lf 1006739467) (lf 3522881) (lf 1153040264211398712) (lf 1006739467)) (node (lf 8781505959783715618958) (lf 1135017065582231619) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 121510062301325) (lf 7379562420672666271798) (lf 121510062301325) (lf 121510062301325)) (node (lf 1941613) (lf 7674512142180183867400) (lf 1941613) (lf 1941613))) (node (node (lf 30238650343447) (lf 3416479) (lf 9003056057440805912656) (lf 30238650343447)) (node (lf 93694038668630720082395158) (lf 95669054717996) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 134155184308372) (lf 1130512367516958732) (lf 134155184308372) (lf 134155184308372)) (node (lf 13577312605488510795824) (lf 108861046964236) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 846763051944411276) (lf 810731500307120152) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1400987) (lf 139654083887216) (lf 1400987) (lf 1400987)) (node (lf 1827019) (lf 1130500274499485732) (lf 1827019) (lf 1827019)) (node (lf 7986815033) (lf 6789194535126662774806) (lf 7986815033) (lf 7986815033)))) (node (node (node (lf 7158066364012550996100) (lf 3490077) (lf 8707691961886615994416) (lf 7158066364012550996100)) (node (lf 15772000427) (lf 810743601377476654) (lf 15772000427) (lf 15772000427)) (node (lf 15503777927) (lf 1080969471201902622) (lf 15503777927) (lf 15503777927)) (node (lf 15906709733) (lf 936857584546742342) (lf 15906709733) (lf 15906709733))) (node (node (lf 112711552835717) (lf 3359063) (lf 135253218738246) (lf 112711552835717)) (node (lf 132504104607919) (lf 1144031961552699459) (lf 132504104607919) (lf 132504104607919)) (node (lf 16040730767) (lf 8855446071655795523656) (lf 16040730767) (lf 16040730767)) (node (lf 132507057823949) (lf 96766150443016) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 819738705199775878) (lf 10469531676) (lf 1153051262549065832) (lf 819738705199775878)) (node (lf 7010591510958326464662) (lf 117659421818926) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804116164807) (lf 1130500273023090702) (lf 135804116164807) (lf 135804116164807)) (node (lf 141303419347121) (lf 90169483231246) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 6510092313) (lf 774708756574732316) (lf 6510092313) (lf 6510092313)) (node (lf 12953559213) (lf 8264916047727113371672) (lf 12953559213) (lf 12953559213)) (node (lf 1843421) (lf 792724804284579878) (lf 1843421) (lf 1843421)) (node (lf 2056435) (lf 129752439291926) (lf 2056435) (lf 2056435)))) (node (node (node (lf 2617319431) (lf 3391789) (lf 9076734929752535203888) (lf 2617319431)) (node (lf 130303739125901) (lf 963869282075697204) (lf 130303739125901) (lf 130303739125901)) (node (lf 114912455614601) (lf 7527172396562072010796) (lf 114912455614601) (lf 114912455614601)) (node (lf 6912794663) (lf 1130537660848177232) (lf 6912794663) (lf 6912794663))) (node (node (lf 95667109314694) (lf 3195235) (lf 134155988795496) (lf 95667109314694)) (node (lf 1482805) (lf 109961363914776) (lf 1482805) (lf 1482805)) (node (lf 62128917192781) (lf 792718755695558664) (lf 62128917192781) (lf 62128917192781)) (node (lf 69826572574827) (lf 134149546344456) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 48932092846103) (lf 13422362691) (lf 48932092846103) (lf 48932092846103)) (node (lf 4362543129) (lf 112162400469046) (lf 4362543129) (lf 4362543129)) (node (lf 5973401625) (lf 698140415546802196) (lf 5973401625) (lf 5973401625)) (node (lf 2007157) (lf 17181032462) (lf 2007157) (lf 2007157))) (node (node (lf 15369347237) (lf 1144000075715338268) (lf 15369347237) (lf 15369347237)) (node (lf 8523341879) (lf 8855337958876459368472) (lf 8523341879) (lf 8523341879)) (node (lf 15101321431) (lf 1130538757541249062) (lf 15101321431) (lf 15101321431)) (node (lf 14093884496544902529086) (lf 91270471270436) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 13356032135) (lf 3424567) (lf 108863999754296) (lf 13356032135)) (node (lf 25841409253391) (lf 1144014371850010678) (lf 25841409253391) (lf 25841409253391)) (node (lf 1679563) (lf 8855337970971087274030) (lf 1679563) (lf 1679563)) (node (lf 13282160193960349040712) (lf 1130534364192292972) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 10268876947) (lf 3457393) (lf 8781623065464292442182) (lf 10268876947)) (node (lf 134702591025317) (lf 123155772080156) (lf 134702591025317) (lf 134702591025317)) (node (lf 1990867) (lf 1098963530357309448) (lf 1990867) (lf 1990867)) (node (lf 140203773452463) (lf 8707908112678497615880) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 119307280490633) (lf 16912769148) (lf 119307280490633) (lf 119307280490633)) (node (lf 516147) (lf 131954818023496) (lf 516147) (lf 516147)) (node (lf 761939) (lf 792718756635082774) (lf 761939) (lf 761939)) (node (lf 69826975031351) (lf 7969822183543728963604) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 8486322024707295297670) (lf 112155286855710) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 106115691389105) (lf 7084333436405832597532) (lf 106115691389105) (lf 106115691389105)) (node (lf 141302345441489) (lf 1107982273275625499) (lf 141302345441489) (lf 141302345441489)) (node (lf 141304358772929) (lf 9076770951952484466724) (lf 141304358772929) (lf 141304358772929))))) (node (node (node (node (lf 1204357) (lf 3211529) (lf 7674737338654227218470) (lf 1204357)) (node (lf 15637880969) (lf 900814494413422636) (lf 15637880969) (lf 15637880969)) (node (lf 56630687899719) (lf 810743593928343582) (lf 56630687899719) (lf 56630687899719)) (node (lf 1925315) (lf 15570526312) (lf 1925315) (lf 1925315))) (node (node (lf 11476787339) (lf 3293511) (lf 9003074058645175894072) (lf 11476787339)) (node (lf 62125695688749) (lf 963882476215304259) (lf 62125695688749) (lf 62125695688749)) (node (lf 990906280989769868) (lf 8265042165009354391606) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 62129722662989) (lf 6789077433839769534472) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 47830836371475) (lf 3539325) (lf 8707908156658962727000) (lf 47830836371475)) (node (lf 93696104730989123407757334) (lf 109962706092076) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 65426915254295) (lf 1062934733606715404) (lf 65426915254295) (lf 65426915254295)) (node (lf 141303419363565) (lf 8707800028486463782924) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 8117414155484147122316) (lf 963853888912908312) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1548349) (lf 7084252369413516525592) (lf 1548349) (lf 1548349)) (node (lf 2056403) (lf 891802896575283236) (lf 2056403) (lf 2056403)) (node (lf 7852466233) (lf 9002803823975835500566) (lf 7852466233) (lf 7852466233)))) (node (node (node (lf 2483101701) (lf 3195173) (lf 108863462883376) (lf 2483101701)) (node (lf 8633859947400709554314) (lf 900815593925050414) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57729796874311) (lf 7379481350381815316524) (lf 57729796874311) (lf 57729796874311)) (node (lf 15906676901) (lf 1044943975603830854) (lf 15906676901) (lf 15906676901))) (node (node (lf 918828891447050372) (lf 3539287) (lf 129756331606096) (lf 918828891447050372)) (node (lf 16174817457) (lf 1135039060579942512) (lf 16174817457) (lf 16174817457)) (node (lf 14966907023) (lf 9372026965513663807564) (lf 14966907023) (lf 14966907023)) (node (lf 132507057627309) (lf 101164197019656) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 963870386017198214) (lf 1597470) (lf 1153052362329145452) (lf 963870386017198214)) (node (lf 9076653869361651826838) (lf 139649654702126) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798002144061571270) (lf 891797947900542990) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 132506789224625) (lf 96766553096206) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 417827) (lf 819744752848519196) (lf 417827) (lf 417827)) (node (lf 12685058205) (lf 6715425574329711493144) (lf 12685058205) (lf 12685058205)) (node (lf 1810637) (lf 16845684774) (lf 1810637) (lf 1810637)) (node (lf 14020088513050675347516) (lf 8560181045397803286550) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 2617434119) (lf 3522861) (lf 9002983982254581809200) (lf 2617434119)) (node (lf 130304812884133) (lf 1135006073083625524) (lf 130304812884133) (lf 130304812884133)) (node (lf 128107668971721) (lf 9298059827641410191404) (lf 128107668971721) (lf 128107668971721)) (node (lf 15638257831) (lf 1130533263338471512) (lf 15638257831) (lf 15638257831))) (node (node (lf 14161191059) (lf 3228009) (lf 134156257230956) (lf 14161191059)) (node (lf 64324987412517) (lf 131951596797976) (lf 64324987412517) (lf 64324987412517)) (node (lf 14027432137) (lf 10402988040) (lf 14027432137) (lf 14027432137)) (node (lf 13503521126143666995246) (lf 7969885227341442498568) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 31337759285257) (lf 13691805772) (lf 31337759285257) (lf 31337759285257)) (node (lf 101717107974297) (lf 138550679928886) (lf 101717107974297) (lf 101717107974297)) (node (lf 15101272279) (lf 828747553519894548) (lf 15101272279) (lf 15101272279)) (node (lf 16443662517) (lf 8560262105793049591822) (lf 16443662517) (lf 16443662517))) (node (node (lf 1368103) (lf 107213926793246) (lf 1368103) (lf 1368103)) (node (lf 12953575607) (lf 9371909843336049639448) (lf 12953575607) (lf 12953575607)) (node (lf 17114587351) (lf 16845766704) (lf 17114587351) (lf 17114587351)) (node (lf 141304358953199) (lf 8707691955289546227748) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 1188989884648439812) (lf 3277113) (lf 130854232637496) (lf 1188989884648439812)) (node (lf 91277957943850287122169870) (lf 918839882200670272) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1663115) (lf 7084369478396991160372) (lf 1663115) (lf 1663115)) (node (lf 132506789388489) (lf 1130538762373087342) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 86321931657349) (lf 3252619) (lf 8707908146763358076998) (lf 86321931657349)) (node (lf 9002857885867424759972) (lf 11543085086) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16309182611) (lf 140747891343368) (lf 16309182611) (lf 16309182611)) (node (lf 1974385) (lf 9002677717688710758412) (lf 1974385) (lf 1974385))) (node (node (lf 972878684850667668) (lf 17046683715) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1564861) (lf 123158993305676) (lf 1564861) (lf 1564861)) (node (lf 778315) (lf 16845553686) (lf 778315) (lf 778315)) (node (lf 140204310323383) (lf 118757188632596) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 15637733541) (lf 131948912074782) (lf 15637733541) (lf 15637733541)) (node (lf 141300197728441) (lf 7379517370382741323804) (lf 141300197728441) (lf 141300197728441)) (node (lf 1153045214564942032) (lf 1130512370469748792) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 141303419248833) (lf 6789194543922755797030) (lf 141303419248833) (lf 141303419248833))))) (node (node (node (node (lf 1204359) (lf 3195149) (lf 8781623047872106397734) (lf 1204359)) (node (lf 1044936279761125512) (lf 963864884029186092) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 12027736542807803314182) (lf 1144009971319816222) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 8929278100447367282850) (lf 15973179502) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 24740957888523) (lf 3490121) (lf 1153055657374416952) (lf 24740957888523)) (node (lf 1369155862660497452) (lf 1135019267223158860) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 14027415751) (lf 9298167919530025418806) (lf 14027415751) (lf 14027415751)) (node (lf 68726792233005) (lf 7969669054559328321544) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 84023517546404981246148614) (lf 3441023) (lf 1153049062452035672) (lf 84023517546404981246148614)) (node (lf 135802505339063) (lf 131952938975276) (lf 135802505339063) (lf 135802505339063)) (node (lf 103367511432038939215151126) (lf 1098963530625744908) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 132507192074449) (lf 9003074034455920082956) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 4362330141) (lf 1134996726496591896) (lf 4362330141) (lf 4362330141)) (node (lf 8389140541) (lf 774702701744472088) (lf 8389140541) (lf 8389140541)) (node (lf 9224371956932425629850) (lf 1062939682415673380) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1693418338862694456) (lf 7969822184643240591382) (lf 1693418338862694456) (lf 1693418338862694456)))) (node (node (node (lf 10000343173) (lf 3326245) (lf 134152230699056) (lf 10000343173)) (node (lf 26941055082509) (lf 1080959579020197934) (lf 26941055082509) (lf 26941055082509)) (node (lf 57729259986953) (lf 7527082324569524437036) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449944167) (lf 1130534361642156102) (lf 7449944167) (lf 7449944167))) (node (node (lf 1171471) (lf 3473755) (lf 17181573200) (lf 1171471)) (node (lf 7717969971) (lf 1144052852273938499) (lf 7717969971) (lf 7717969971)) (node (lf 999913480043151502) (lf 96767426125872) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 139104127393965) (lf 8560117987306438590472) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 13745439023113) (lf 13087653934) (lf 1153056760912593012) (lf 13745439023113)) (node (lf 31339772813337) (lf 112162266251316) (lf 31339772813337) (lf 31339772813337)) (node (lf 9076798002144061472918) (lf 1044920335231418382) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9445818464106941382832) (lf 1153018271159943182) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 1466531) (lf 918820090991370268) (lf 1466531) (lf 1466531)) (node (lf 16980091037) (lf 8264961083723387158552) (lf 16980091037) (lf 16980091037)) (node (lf 14832738461) (lf 1130517866820010022) (lf 14832738461) (lf 14832738461)) (node (lf 141304224719085) (lf 8560262110191096102934) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 10134560903) (lf 3211569) (lf 1153049059767681072) (lf 10134560903)) (node (lf 8707655931444491223180) (lf 878307492667850806) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1044953874766045382) (lf 9372026947921477763116) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 16577781959) (lf 1108004265991782488) (lf 16577781959) (lf 16577781959))) (node (node (lf 1220629) (lf 3391851) (lf 17181818990) (lf 1220629)) (node (lf 64325524299813) (lf 94568469331996) (lf 64325524299813) (lf 64325524299813)) (node (lf 16174948553) (lf 936833943771676680) (lf 16174948553) (lf 16174948553)) (node (lf 132507192058031) (lf 7969930263337716285448) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 5972893705) (lf 15033720928) (lf 5972893705) (lf 5972893705)) (node (lf 12953526453) (lf 117660629778496) (lf 12953526453) (lf 12953526453)) (node (lf 123709622509721) (lf 1130531059751780372) (lf 123709622509721) (lf 123709622509721)) (node (lf 1135041812513980596) (lf 7969669061156398088212) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 10847144907794593103878) (lf 98960543219742) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 17114325175) (lf 918820090991067164) (lf 17114325175) (lf 17114325175)) (node (lf 6510288977) (lf 972874286937866288) (lf 6510288977) (lf 6510288977)) (node (lf 9445881521099733975230) (lf 118758262374436) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 10268778631) (lf 3473723) (lf 7674737348549831868472) (lf 10268778631)) (node (lf 131403384971407) (lf 1080969471201927232) (lf 131403384971407) (lf 131403384971407)) (node (lf 12249124504285802504266) (lf 8265006135112823734324) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 1080992019110461640) (lf 140754334695542) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 10268876933) (lf 3449251) (lf 1153056757825585222) (lf 10268876933)) (node (lf 9002857885867424645268) (lf 12885426206) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16443482329) (lf 738675560435449868) (lf 16443482329) (lf 16443482329)) (node (lf 62129856913489) (lf 6789149493632830849036) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 237595) (lf 878287699444989976) (lf 237595) (lf 237595)) (node (lf 2056381) (lf 123159664394326) (lf 2056381) (lf 2056381)) (node (lf 614427) (lf 972862741730230294) (lf 614427) (lf 614427)) (node (lf 1144050111280234678) (lf 8781587009179482718228) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 12416508041) (lf 138551552344094) (lf 12416508041) (lf 12416508041)) (node (lf 9445602264933595545776) (lf 8855301932278463594524) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 843843) (lf 1130534360702631992) (lf 843843) (lf 843843)) (node (lf 1157564758318907584) (lf 9076590809066900946982) (lf 1157564758318907584) (lf 1157564758318907584))))) (node (node (node (node (lf 1335435) (lf 3277077) (lf 9076897053841562697766) (lf 1335435)) (node (lf 3154485291) (lf 1135001675037114412) (lf 3154485291) (lf 3154485291)) (node (lf 13490512007) (lf 1144013269854748702) (lf 13490512007) (lf 13490512007)) (node (lf 7047258149) (lf 16510050422) (lf 7047258149) (lf 7047258149))) (node (node (lf 112710479093899) (lf 3457357) (lf 127556637229126) (lf 112710479093899)) (node (lf 106114751783085) (lf 1008923977362178134) (lf 106114751783085) (lf 106114751783085)) (node (lf 16040730823) (lf 9298239982621621616704) (lf 16040730823) (lf 16040730823)) (node (lf 139104127639757) (lf 6789149491433807593480) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 118207768879239) (lf 10939990040) (lf 9076870059731589120088) (lf 118207768879239)) (node (lf 135801968418983) (lf 100067235512366) (lf 135801968418983) (lf 135801968418983)) (node (lf 122610110881991) (lf 1130485979371716622) (lf 122610110881991) (lf 122610110881991)) (node (lf 132507191877809) (lf 6789077437138304417806) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 6510092319) (lf 1143997876692082712) (lf 6510092319) (lf 6510092319)) (node (lf 4094009373) (lf 6420241640352802766872) (lf 4094009373) (lf 4094009373)) (node (lf 6510321693) (lf 1098968479434702884) (lf 6510321693) (lf 6510321693)) (node (lf 1040507) (lf 108861718052886) (lf 1040507) (lf 1040507)))) (node (node (node (lf 11074183301) (lf 3260711) (lf 7969885249331675054128) (lf 11074183301)) (node (lf 90673421238059478307651620) (lf 878307492533633076) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 57730333745161) (lf 7379562415175108132908) (lf 57730333745161) (lf 57730333745161)) (node (lf 7449927751) (lf 140750777180230) (lf 7449927751) (lf 7449927751))) (node (node (lf 1215997190170861574) (lf 3408225) (lf 134154915053656) (lf 1215997190170861574)) (node (lf 12282388627) (lf 95667712540696) (lf 12282388627) (lf 12282388627)) (node (lf 1071978770662473870) (lf 698140414741495816) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 9298240007368015970476) (lf 118756383326216) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 3825410071) (lf 12886237248) (lf 3825410071) (lf 3825410071)) (node (lf 3825655833) (lf 138550545711156) (lf 3825655833) (lf 3825655833)) (node (lf 6510288983) (lf 1098963530759962638) (lf 6510288983) (lf 6510288983)) (node (lf 16443662547) (lf 118756785979406) (lf 16443662547) (lf 16443662547))) (node (node (lf 10773348923200854310916) (lf 1080971123422527516) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 4362592287) (lf 9298023787849274884120) (lf 4362592287) (lf 4362592287)) (node (lf 6510338079) (lf 1130531060959739942) (lf 6510338079) (lf 6510338079)) (node (lf 9445872513899808129212) (lf 9076843001849941131286) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 11208351879) (lf 3391797) (lf 9076870037741356564528) (lf 11208351879)) (node (lf 26941189349415) (lf 1008906383028650038) (lf 26941189349415) (lf 26941189349415)) (node (lf 8560262142083443769480) (lf 7896026214343152943150) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1908841) (lf 1130534363923857512) (lf 1908841) (lf 1908841))) (node (node (lf 10182836929063844724740) (lf 3342703) (lf 8560226107782356140102) (lf 10182836929063844724740)) (node (lf 101716973740181) (lf 105563585773596) (lf 101716973740181) (lf 101716973740181)) (node (lf 132506252353741) (lf 1044920334828765192) (lf 132506252353741) (lf 132506252353741)) (node (lf 17114718443) (lf 1153035862943596552) (lf 17114718443) (lf 17114718443))) (node (node (lf 119307280507029) (lf 16107462768) (lf 119307280507029) (lf 119307280507029)) (node (lf 864792845495992472) (lf 139650862661696) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 14564270233) (lf 738675561106538518) (lf 14564270233) (lf 14564270233)) (node (lf 8523800663) (lf 96766955749396) (lf 8523800663) (lf 8523800663))) (node (node (lf 15503581351) (lf 105557613084702) (lf 15503581351) (lf 15503581351)) (node (lf 4362592313) (lf 7379472334386467536924) (lf 4362592313) (lf 4362592313)) (node (lf 141302345490641) (lf 1130533260654116912) (lf 141302345490641) (lf 141302345490641)) (node (lf 141304359002337) (lf 17181212708) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 110511187370117) (lf 3375425) (lf 8560262128882793775160) (lf 110511187370117)) (node (lf 7010555477762724118670) (lf 918844280247222339) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12249124504285802504204) (lf 8855355988668131672116) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 15906726091) (lf 78074452492296) (lf 15906726091) (lf 15906726091))) (node (node (lf 12147990677) (lf 3187075) (lf 9002983999846767853648) (lf 12147990677)) (node (lf 65424767508519) (lf 15033171998) (lf 65424767508519) (lf 65424767508519)) (node (lf 120960776290452) (lf 828747552983023628) (lf 120960776290452) (lf 120960776290452)) (node (lf 62129722499121) (lf 7969786150348663422988) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1269899) (lf 774708756306296856) (lf 1269899) (lf 1269899)) (node (lf 2056383) (lf 131956428636256) (lf 2056383) (lf 2056383)) (node (lf 1810635) (lf 1130534358420930582) (lf 1810635) (lf 1810635)) (node (lf 7986913385) (lf 6494001593950499291158) (lf 7986913385) (lf 7986913385))) (node (node (lf 11879620745) (lf 783720904101576748) (lf 11879620745) (lf 11879620745)) (node (lf 1153027620096901296) (lf 8855337961075482624028) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1990885) (lf 140749837656120) (lf 1990885) (lf 1990885)) (node (lf 3195139) (lf 108862791794726) (lf 3195139) (lf 3195139)))))))
set_option maxRecDepth 524288 in
private def p35575 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a6e2e385eaa53303cc2d98500a52f136494ac5c90bdd136e26d86c2a36f0f648db412f872e0e441c98c3a825704bc00b812aa527119c25b46c38b4e156c2f546bf8d8617f435f529186ee0dbc3ef87d8a51f242c425c8e91095213e48791731112213a192c325063a084a946c5b303114a2e33e86eca513022405543178e7a1d5a189c31706260e32943c5a70bd54a1636284b4a5070f541934f4d8c2a009a7a5c0cb025106360bd818c91a721f446941bf835200c411e81be831b16cc0c64f319e623d3437e8f4aa5030224063527f8b9a165a93ec089015d49ee3d287a30fe91dee8c5838d0e860b123bbc7770c0e1dea93cc0eb24cd11fe1e8847ea4ef15ec2bf84b4a4eb169c90145f385520fea2f8c5f30af617c2939c5ad240549c648e887b86da222443d526f861649b648b886791ee219a935c6510f9e1dd2934c4ef0b6603ac28052678b6644f2932c31d0a61498e0bd818c8fa71f4c930c3d10dd9415604480aca047408c82a525f836a0894013525d95762ae40cc8acca4b705ec0bf80aca46749349198072a46f012491b5207a292481a92cc08d0159495e17f81d8a4ab0984590488b87a20fd23fec80d0ffa222c926525389ce1d12928c0190c2d493e323924d8802105a890d1210f1a1e2c8425121a12a1e44890524b8b1612da924c40100a61062476c8dd11d9491e15c838ca48b1e0c3c0907ea4870dd41c38252a48306cc32a8616a47f06ac09e830500da48f60ec923ba2ba2032911c431244548e62e484b6a3ff01548ff4d5d80de20be4178901101d216647788589a3334640c18d5ca4634574465485591fe2152911d223246201ba451d217114548de2008417246b01bc919c88b246323fc406522f887a10bc66a522d844609fa915c055096d48a637580c7096d489e5ad8ae9032e2c02912c6170f4e1d042cb5223880206ac41c888b03b21d9420c522195d20664580521f877a0f9290ec90911eb1e5c402c80511e9486e1cb87aea43316743d644138802104a90bc8ff111548562c18595091d484e0d481be97ab2fc45ea819b17211ebe3ce87aea423015c042520f9576065c56244f189e2165a6a3c05500b612da3d6c79d0f5932fe5658ac302262aea65ecd47197e04d465e4d47829204f46a3520d8f3a0e743d7520b8c9219da904c19b16011cfe3d3873ea40f0d74081520588ce123a901c5c90bd51cfe39f8596a4030b4430f8033038147fe111808f018d02d63a987bc816302c400680b4a3fb16bc24751fb8f4a173c3b887d6a3f31d443a68616a3ef1e7c3af87c4a3eb0e8434b87b28f7f1e941e985cb0fce1f5c32883ab0b561efc33e83fe8ad3172c8fa447f84460a7c142447b88f615a423f51f58f4a1f9c8f9c3d30fb120062da87be87ff1e8c3de87bf0e7a18b430b43fd87fe0dbc1fe47ff801220043ff51f1811a120c05751efa29a22f28c8c29f2321415682490250f124152811d1ef20461e1c82851ef8f221e1481651ed87b21f6a8f5c61f037d475e20391d6a3d3139429951e78a4210a28f2c2c107193ff67fd87851ff9406e8f190130f12406a8f1c7910f0e40628f0c2b906511f6e3d287da90df237443751df89ca165a8eec5af0b2d236647f88d88a53125c24e85290b2d34f669e8d3b0b2d476e480882ea3b31cf43bc51d78a46110c2144837819a0e32401c803106d024e0bf8092a3ab16a423384d1091d474e0e28026a3a3128424f8284a39f16041c641e78366079a8e6c0d1024d472e0658126a393136c2f548278b5a209a8e3c3b30315471607e80eb004d470e07380f7004d47063068756a37f088c142418b8b66062a8dec5af09fd46ee1ae91b9874e0aa41fa51ad82f646b28dbc7a50ba21bac3ec51b58366196c0f3481991de20628d9c3ab07f546ae0bd91aa903f237440f51b18f461efa453c913114d211e4838846915b230c45651af900a22aa8d4c17b235146b62db91ab875206328a0c5b7228146a62dc83b70319469e3a4839d0f61469633e86baa31f0a8c8c751a392221c1a8d0c2230501467e3258676a33b088c35a81c704a9466e31487570c0e19da8ccc5fb0ee9465e32887749223244448988e091cf45c4349890b0e0e201e40388e6a2e30e7c8b85195a29a240a8c9c915120a460a8c8c3a707e9460e1cd9182a31f0d741fa514786b2451a8c6c3810511462e0da81b7071946261118258a30f04840b6516fa2de2d9a8c2c7a3076a1adc3e051638f3a458a8c1c79d0b4a1d243d851818776459a412c907104945fe8b583e4a2fb0eb4111829d038645ec2448254a2f7070c1d68252a2f3220442fc90710bd45de204840b0b2d25164a48945004d45d615a82dca2e71a4c12051718b4a1a4c3d9516f85262c3a8b6c79d06861d241f287af22d724144405169875e03c489e5167856a0c2a8b2c35502e1458e2d287b0a2c303e40b9515f905a457647f8838910f24741f2880b9016221a462c7fd118a17e28adc35522b301dc08e8170a2af09bc48c885391d2214a8aac3d907a21fca428c91310a1454e0658026a2a31394280514f91c6241648389049053244c414482b918620aa8a6c9131221452e1b88328a2930d5c8a3c3a507e945161d68254a2872444489887ea28305ec054882787660632404c809104d44fe1db85b9031705ec079818aa27b05ec0c5513b810605ca89cc46d0969) (ReplayFast.packedGroup 6 0x1cf498e5361958e2d8c0848af8817b098405e535f80b602129aec3a922794d6e5a2811316c54d6638a8676a6af2d340898b78a6ab16dc0c4535389fe4d462c6848ea69f161c2f5534d83322b829a5c05b234d4d262358092a68f363c6c88596a68b015c09453438b92158a99cc46f09754c5e0259316a65f18f40eb52a78ca610a2451c63b0e02493445184cc817f012c13081d7254e02fa990c04d25514916922924ea5e716142c684b6a5b30f5419452d78fde0ff2956c5ad031102f605e92a703ad4aa6927864704c24916448884303ad48fe90185c92671488e7eb842d1fa547de2b18bbd8b4e4a525cec5c925252e4e5de8b9d032e2e4a8fac57b09fd47ae3138676a3c7196c21451a78c9a10a28ced2030b924cba8c0c645244545ce022923e822b18f408a517180964aa2473c79d11cd3ff630d92d6922719449904907a3c63ff2480c3a122e523fe021931691ef011c96248ef80a64b62474c4012559235e02992f291ab1dfc92248c9835247aa461c79d23e902d63d180b48f7f1efc2b448c18b8247da3dac79d0f6906f60d481bc837706a40dd41c1835207020c2c177030922ee19a9180832705e40c941d38356074a20cc4010831075e0d581d683ab06ac0ea47c78f3e1f1a3e6c79f0f991f263cf87c88f8b1e7c3e248b9853a467245bc79d22e122263ce91a68f631e743d8441b8802106a3d9c79d0f651f2e3cf87ca90db22244364879918621e2450c8c31181225e46188a090fb230c44b481590fa2052447c8bb111d227e474889e912b23a444a489391ee224a430c8f710c122ce48388b290ef241c43b47fb920e1fea44dc907113519ee489867a9163244c45848639226218a452c8ef1149205e4808816801323fc004467b91aa19ea459c8d70cf517e646485f88af322dc2bc48b1916215e243cc8b90af121de459857886db21e41b6487590ea0db2439c87706d91fee439836c80131fec004528d82f64a32969c04d25a54a762a7929ca58f014c963432f880e0cba929c7a724a506fe31181bea49f014c92752918b964a42400c7a3100146461e89190a3e71e948f951d780ca475a413c17b104d03560be80d48e8b1e9c3a2422f836a08ba3eac7a50fa91f5e3d287d68fb31e943ec418782f6061a0c4c17b0311063e0bd818e839b06c40e646858f521a123dec7a30f791eee3d187ba8853101c21442c5836e0b123e0c7a30f814d061d19162a61f1744987530b8cae4c2a8fdc3d723f546d603391b4a30b16d48c2533f87020dec194533d95da1d8456e533b89ca14ba12dc46f0b2d095e12b837304b54ce62bf84baa66f021c05e53358896101c290832ea66719f435c53318af64cbe2bf84b6908721f4421532d86220e32995c05501094c76328931ca46348c433351398cfa44e229bc63b0a6d4ca6328867d0c2d4c9e0b1812aa56b4ad433353258b1a14e2991c46709694ace20092b2a6434adc3b9531f835609ac0eb41d983560762970c1ab0c7a4b8220bc40105f24b1c421887d082d4c763e78772882f224420b531b805a054403853198186009a959c50d083122d60d592b29157144c2bc88ab11ee22d298bc63d25894c5633f8596a62718b433e87b70d71234e40a88d30ccd4c464698814a61f1bac8f652d78dfa199a295c52b25ad4c3642185f910fa2322952c065254913ce2798596895f12bc2cb530b880e019429684288273013c09c53098b5e140225ec4670b2d12e625c858709794c1e05e881b91fe206a46dc8ef11b54c1642a8296a607191c02981ab04c64c0a973c1ab25cd4c0e33c81d726031b3c46fc84310fa237a41cc83911fe203403652ff8fc64bf62e585eea5f717448bb4871922621c41b644958b5e125297cc3d30fca0fea962c1ab25894bde39e8772a5eb189c33e870d0d7910562008414a5e70bf496352f182ce4bbe01b8084a57f014c95f92c68a0f4a9c05e45038a0615f4283482380a6208a95fd2bf10854bb61d38252a5d74934446c0bd103a2232974c58d0b0e14ba973c1d70532215642a8838a5cb0dcc13f52e3879e0c9c1b883f4904323fc41052e185fa0762171c58d0a5d0b7e17182df0719208e41192bb24ad4b7e23384baa4af06ac92b52dd8a121dda952c64d080e112495252db8c12182c01352d988020c1495692c725774aec44752d78a4e165a8f3c4070c9611248f352d58c7e1b3a969c63f24994b460ed8776864717443ed431f863e0c8c1c652cf8bea48da463c901118e17e2966c1ab008e495e322925680eb19f435e407380e6000403a52cb8c8e48da366c6f50d994b263219236a58f06ac32381d8a47b06ac0a182fd247a01ca962c26103ad4b0e17c92c18a121de295fc87d1122493a411c4010c86142c20c45378a6e210a08ac1ab027e0bf408a882303b14af63bb87790ca215a295dc8bb10814ae693592b78c1a1bb295ad21711954ace13181d68a6f21f4448924c8a6b14d42c28536a563154c8f452af808a045c002807091bb0c1446e52ad8c86144420c48139176204a197c65700b610a2196c32d06f20cba955c03524f948060d4920091bb06ac46e52a9835609840eb80b9254f20f440ec8ef10394a962918428a547003c0058126a543002c09448dd8c7a013c0ec41398356032409c82fd03b2045c411c83f05ef237441142f385ee0dc4179529f8b9a1074297529d8b4e)) (q (ReplayFast.packedGroup 6 0x471c5705471872e1a448b6546f8ca20ffaa36c6dd050151ae15f9398a87f1fa4a1f544f8ebe1f229a6c18b28cd47660bc879d0b3a0e74438890311111c1e2b483d30b961f5c32891d885af1c1c9a683a705ae0aa4a1442d785ae2daaa26c2dd10c224243d8534d874e062c95c4f3187a60e9c3f08f3107f54ae69a68b649e6346a42dc824b23610b5e1d3946b289e51348c882a907ea0f3c1bd83790dde1f0c1fe87f10b8a0f343838b450ec21f2448b886721122cd419c82b505ae0c2c184865f0322073c109821900ee2d940cc8ae1228246a45b084e304a24a042638f30a113070c79290258f6e095216bc3a7289a51ac8c882a907fa1bbc3e183f506f60f3c5a28b230d9617141e687610f9224644039025122e2014433891506f21e7c38387990f2a14ec3a38f25166a0b5c84690890ca24ae2792c1c305dd0b5e0bc82b506160c24082819104be05c43fd820700ee0b5c12992811e494096382868704aa070c0e38b35067240a49ac9024a8d70d743835461874e0a7ca0e545d89ca14c2a26c707289a5174a28544da8c2513c38383a7289a0d4c1ac818b28ce51a46548199180151863f58b66a89b1f0c1d387f1289a32a40cc818b180151361569461074e0fd41e7944d28ce51a62e29413122a2414a348bfd230631f2a34c1990b3a22245f65467991e06645f75461874e0fd41bc9460a8cb4d04a31c0f90e8e0bc2a30c0f928bf070c176545d855a2d9aa27c707289e516e1ae82a907f951461ae83fca89f513c383835d0fde2d9c8c885c5079a51443e586cb1645516607c837905e151463f68b69122a2414a288ae1074616943d986870d222d842d3855d09a24d3e9a78490a8a30aa4a2854558aba17aaa28c095122a241441283a707ea0de4a2a8ae12682460c2d281850e8e514459a54578aae480aa2ac3a315c1514e07c82f0a8a3035c178544f8e0e51361d3818aa897017c01354498d962e6a9fac5ff27e9511e2e485eca88b169c2f7544384be0c22383c707158d51062d68bd4a87f1ab48d85439921a22842ec51a38ec20c2a383c19b16a60aa43834b9ba3461f2a383c19515c206745b28827013a04cc5cd85ad227a00ec0cd8b530b9250a45b58bd516ce1c1c36286cb164611fc062927912891c1ea148b6b0b8a0f342d6913d22822d84a1c85ef0bda0fec1fe84c107a20f3c1998b23168a041c3838b69287b13ec3de543b8ec23f12383c5c5079a168434887cb122a245c48c891b120a219c403882b0f661c1c0c9836104c20c1aa1cc5ad0fda1f2c5b489150b4224144449437a84e2cd2610c89b08f92f563f7929697732be40cd8ac697370e9c1d98bd5177206840cb8b9a97732ee40ca8c20a86b4a3c11f543390a609b2a18c915285f2414444542d87ea50ae1bd8254a8530f4c3f383faa84f03fc89e51358ec244d2a12d1950f61508e3cb9421900a245aa0fd195282550761e883faa837035ca0cc5ad26b9505e3b387c8a82b042c1855413878e50463b087c8a81f161427e540d856a21c2a05c5c70a9e17b2a04c8051211501e456891aa80b225c48654038e92500648493ff900a1e6a9fecf4f03223eda9fdc90b113e11f29fcc253044e1ae29fbc62d0eae4fd630686b8a7e70f340c987c9020a4fc63ac832aa7df076c13f4f838d2e3c62751c5ad23552ffe0ca8bfe9d270f3c1a983f89d1b3e0c749805300a23a32749cf831d46013c7494f83808a011c0248f82a69711349a550cf8c52433a9f6c04300d9454e02e9152a7d7191c0eb4d5d9aba4eaa9f4c0cd05894f9e0178d5d27a94f9631e8047265e076415a83c310e709bc4298872a7c718f430f87010ccd4da63779368a7c3217416e53df83222bd2134c61f005e18f4021880f101a476c8ae88c9038223fc99781d9056a0e64133826927bb21c4422824083770b440dd53db908210ac409806ea7b3189416c806d105e07029ebc8a90a254f5630f93aaa7a718ec21b802f27a3187c9e546838d0608ba9e7c61f0c6e1be49d093aaa79b00ac021806ea797234c03753c9892e147628f851d0b2d037e06f81c0a78f23449e2c81300e54f0e2db848ca6d718dc9b544af895612ba45ac64111694f0632088f6a77b0b4c9de53bf8c5219da9dec62503814eee31f93b9805648da9dbc4690d094ed615c832aa7671904023826b276301bc91d81d6a60f4c1c40644cb914a132a908c16324214ebe1e79148a56b4ad492653ad80964e9a9d5c031046e484a9d4c04f05fa07629d3c08701794e962bd8532a74703e48a853a1a3b62334333527f89ca49fa9cfc5a709fe4e762c285eaa737060c56b5369a6d2199a9ccc4e901a94e5e2868b62a6b319249ac40df9066207c06f5395957e2b141468abca7270e9c1fa837b04b12f1693887c697232e449568bc4a7230034063538f81e20ebc2db913ca71b03c41d7848722794e2e432830aa713191c029826324894e1e2bd84b4a70b09f432a81e689e713e427952b380a24aca9bac35307e91a06123868126e94e0e1e783f6911b0134969826511194e0615c82eca6ff0b04929537d8456185a9bdc5850b1a12ea9bcc58b0b2a12da9bbc6050d714dd6045822ea6e7161427f47bb8b561eea970c04f25c14dc63a0931ca6df169c27f536d8a9614fc565536ba49a1bdc95a4bb5828e0c042878bb4a6d3232c9b3d217249d4d9617c8778a6c7) (q (ReplayFast.packedGroup 6 0x2cd2654c65f0f25329e1ec87d8825f0d6c0974ca58b5a45a264cc0f1193504be5e38af9193204ba650cc49194a1a546504ca38b56172c3ef85ee993b2d9c34a8b6099370edc89e4c8f876e323c8d44c99a27e2f7a647c4891001321e2d594a8825f0d540974bfb87ca450c3e4412f978e2be416b8bfb16a60efc0978c8722de2cd45878c7316d1321e16b8af9178e2fec5b34c738d2645b25fdcbdf0b5a2fec634c4df0aba480a5fdc33317be16b45a287e3252d2d160bc94e917f60efc0978b35161e2d145b48b61056a30fe3a48697297a45b4481890910e22184a5b4bfb987e31cc64d8c87193a32641d087490b8a504c8ca94bc97bf2b840cb8b52978f0b5c57c8bc717f62f7a632c3d30fce543a601c7ef293d3006431885c97df16aca6c4bed8b3a22225efc35d17da3134a73951117bd2fb61ae8c6518d22d9c15794cb07fa1f945f783a9074a2fb25f7c35d26ea0fd41bc83b91802062c5f78c0328ce06642e2876119521f2448a890528c930060c58bec97df062c5fe94eb1802300c5f785bf0b3a504c635c915120a518c3d84c6598ca31a663487ef16cd31a61ae83fd055e2d9a632cc65191e0d746348b67055e31ac1dc83f498d7463c1ae82af29964be49ba8cad18d6328c6484c6998ca323c5b3918f06ba0abca65937518d1328e10f82b523b131a61e685bf073205e49a6941129fe245448b821f10be219c40294d318d1323e1d492b898cb0b1c1ae8179194e0abca6583fd19521f9465583cd0b8a31941b8836f07522ff4a34918328ce240c8a687c90eb21d7c1958121194531961cc918f26ea3194647821f29fd2fee5e38af917f651f28c7c3d1231d51f6a8892b897f72f1c16b8b0f17f61f9c2b4947d0d8a1c1c5b494eb0d262b8445b890b10960d741fe828b0546239c59184c129824bf404c85a916c11c1e3f383ab0b561ef4a40941f0aae1c1a5fdcb6b178e54445e382d7161e2feca8d835315f217141e68ae1116e240c8a695050f921b2c3ac875f16462d8c090951d83b60cb2a8dcb69283f0eac3f68e9297f72d1457c85c505ae2c3ca8d8bfb283e22da5fdc2d715f22c3c349951d07422be42e28bc72826245448287b30b4254445fd85c90aba547e26885eaaa3b0e842e28599283e1ecaa8dd51b0b562da2a8dcb690fda2f1ca8cc5c92a2f15742f65515875646c2a89c9152a0954461d4818aa8fb16b41d4913d07a61f9c2e5947d07f1543e1d2835907f15436147821f0d2a0264120550b8e921e5a7ded30b23c60ca27a9cfbd03223d4aa84c6cb2a09541e090832aaa0b0f342e287caa9eb172c2f64c7d87a61f841fc4bed97da066463e54ed88de024aa75c3a1073e3002a55c0f1030d50de3488c4b898e2e6a5efcc4b03322f7a601cc03033232aa5e3caf905ae2f1ca758ac7033a2d94a559436a9b31fb48d854ab8b5a0ea4587869329da1fb45b45437a9d60b5c57c8bc7158e06745b28ea3075216b489e94d90b8a0f3458794f529562da41d084d1286e240c8a687c90ebe480c2a78b62a86f1ebc3a49436a9571fb43de91b1091252aaa7acb0f007602545b0927d015e022ca8294f516d154162e283cd074216843d989031216453442587cb282653043628b4516460f3c1518284a56f181c95b55038b421ecaa80c2e90ead4f7610f93dca9ff1e7c3b082b524e21f22a6cc3a902f62d942d68ea3227a00ec5b587a50fce172ca6c92fca9fb1d24a265449851e5122a7ac7ed0f7a13eca2354f38e864fa2a75d4eb15f12ffe1d283f8978f2be4a7a94f317fe2f1aa79caf929e6169c57c8bd529e553ee3af94f9a43a4d02a7bc79728421f22a7acaf929e616b45ea8b66a5fb1f9c97e54f396ca067456354f1879e5252a77c871108a08faa76c6870d2646c45b454eb958e065457054e98f3e1e7465654e7855e4b5a166c2cd030953962d69296a9c7169c94b54e189be16a497f54df8fde502e2d3940aa9bb0ea493354db88fa15bc2ec54d98bda47c427954d78d961f1aa6ac1db0501534e15a83c70e920ce43b082db0f2a0c240dc865f039e084aa68c37306de0dc40ed82810f9e0ca2a67c2b506720b6aa66c3a907f1532e3f594c9855e0ff2a63c6310c5e1f02a62c3d105460feaa61c3d1054e0feaa08c5bd2821530610f828f048152fe2d887bca97b1a5c2d087b4a9770edc8d854b98b42230aa56c467091921261c994ad11020f941b4836704820b744308848a95b211c42f94aca96f0dac11982daa96b0e4c149890106d245b2a59c36705b952c621384b8a95f171c2f754ad84820dac16e54ab89f617c2a54c7e9252d529e0dc8214a94b078c941469d8d521a7430b54a38782513e2e0944ea9430f043e4549f89b217c29bac3cf26e952763a4947aa93715742f85499864e0ca4090891285af0b5c57c5497a80e145aa4ac35107e9524e15a8339289952462de9412a91f0ab497c546f8b560ed42e587df07ae46c43eb87d90d4251baa1fc3b5287d52363278676a9171b2c3e554898be217ac2e587f290f321e44865487a2fe1ec2a42c5c52825520e34883e522d61ecaa02d40508ed51fe2d6947ea903172c3ef85eca8ff209c89e803b013a038c013547d82d217b2a3dc2b5289951e60e78308a89b0e74a26543f8b5650faa3bc5ad227951ce3b087c928421e5216bc2d728e62d4aa3ac5c909b217aaa39c1971772) (ReplayFast.packedGroup 6 0x54c40e48d8a812f025c00441c98cbe2d4c0038ccf1a0254d439b86ef080e16540be858302fe06c4013848f007e385c6a886372a72199c30e8e1b0f6e18bc0e481c50eae54ee30686c0aa7300ac468881300e6205c0999537a78e35b2a9ac70f1c4554c69ea93e7279e20d40218045102601cc09993c71afa12c468e4b53999e2d4ca9855338056541a9e9c04927a554c600387111a02385c0158637246e380a5a9d5011c16001c3888b0f8942110c6e6838706ea0df41c18285164634f432d81e723c6475c290832b03d60d441298b53051a2c3a975c5950b1612d2446c087111932ee387867d0ca21f3c25386ed19760974043804d25d554be3878ceeaa0314ec00387910f161e142c185911bd6386c7118e1f0c5a1cf43db950109fd54b60248418a79719f492053c782fa148c0944f4d82fa05fc3098f4ca7571edc27e539b8e4619da96dc2f9258d365e0be817f25b5353e30286c09007200c2fc4d0f8c4e1c8c22786769883189c61ec70d0ced2f869638841111e106a5d2c43b025d001e0038dcc91a720bc0364007800e384a40bc045026e01b204dc03709fd001e1ba838704b2365c0038ccf1a0208ec0bd803727363542003cd01102e365c01480070136216c4698ba5094e34da5d2c0490dfa186c21b863b2795234e70786fd0c3610dc31d88d32799216e24f8e02903310f42588e2e800f001c04d44918862381a04dc5950b06124411d8375070e0964a908b10800f216c40b8d97093e0dd40038623275620b48ae823b070e09647018e1b00921c5c04d81f91b5a191c96284a71a55026e2c183750f8206e42ca838305de37ac1698d0f092630da003c623275620c440c8649047600a43148ba50136001c6ae842b17c21c5c33b4be184760dd41c382590b2a160c2488b10974b00a431486230c92548438b8677085611146ae80491c05216e40b86490476365c1ba838704b216542c1859110b6362c01f862b0392081424993c7174a548438b8677089e13fa5d2c64906ea160c61b8c3d23621c549df8d5102f62f842c1859101b62e942af84fe987b05ec5f08c3706ea0df42c18591187a036c5d284ff0abe4d641fb8c41068637fa61ecc3706fa0e0c6a7875706721cf41948c3ca78f160c2c885049a1f30e43488c3a90b707bc6c54817a78e09746cb88171c2e216c6804857a3b6215a42dc6f504760a5c42b91db037e333c01c8d8a902f4f1c12e8d970052205c6878d8b0c46484c4188859052e1bd470b4817870e0df49e38281050a365c01f825d0052205c70b86f51a0208ec14b885b102601b46a88133026e053c6b68deb25470c6495148178092001c6808e170dea08ec14b8857102e026c70184a12a414c46988806eaa57011c45a53c79b2e4f1c70b8d0f2a5633dc31186f50052484c41888592a4654a4678552ba78e385c37a8d0f02fe362c0df883110b254a40638d2aaa53099414b53c79c2e365c37a803f0072340411d8ccf1aa24f1c6d682630c82011c14b885503ad4f1e0f581ef1bd6383c0a7863729d64f1c7fe54eb86fa0e0c2158437087a10fc7018e071c1646d48f1865b23ae148419554d9a602075a6cbcdcd1b2e384c11d8d009b2f0dd41c382591b2e05fc0be81b1004e18040e6817b06fa273c4d49149032e28326cbd4eb06ea0e1c12c817d06fa05fc6e68d97050206cc0138d0f1265365e68794e92a4616540be858b02fe34f40d98027080e12fa687cd9729b2343a6cbc2370476365a69ecd3d04ca09846e04d3d8b2a162c2c185911a46098c69e552382fe031aa75cdcd06ea0e1c12c837d29d6384ca91827f1a0208eca7495279b5a098469555239c260dd41c382590b2a160c2538491094e549c11d9522aa4f129c68486ff2a4e33dc11c9523aa42548aa93c4a702fa05fc0d880272a422a5436e80c6aa4b48ec037552382fa05fc5098a15004d548670384751a01546e11b8930a9d705f40bf81b3004e53ac70955078c7648daa75cd01047624caa74c17d02fe280c4ff8026a9b308e467b40b58b620ec405a54d383b60d5410c54bd8d361a9c30b54bb8c5a13f2a55c867110552a68d4803b1935527e0d281a7157151f6272855109fd476617591d8a8d3102424654678cd2108422b5465814a063aa08c55316892f1e26992de97732b7c0cc8af680eb1c4403a412f978e04bc5dc48798f3a21e25e3cbc716a54fee28e84b6a69b48ec0ec533f876e1ef297cc5a127f652f2097cbc715f204bc5a9819f16c94ae62dc94ba993716e464d4c7387260a3463951d98c62073264cc5b9193145be1aa81e10421450e2e68425097d0a1e3758283850e0dec1414cad812a32ae079928c994f0ebca5548c38b3650e44614c73843e09025efc6ab091904be5e3812f16a52dae26c87f296d31f8c424c6db194d0b5e3ac8328825f0b5c57c8bc717be32942d683bf025e212459a8b0f16d60e4465192ff16d245bc6398b6690f321e43d94c9d8ee2541a5b0c7590fad21260978af9077e32942d682d7166a2c3c5b583430722134426c916f193a45b45b483b72352326c3ef87bd012a035c3a38848968b03cc27f494583b64cfc140412f8aba0b5c57c8bc7025e0efc655839106861f0c65285ad161e062c079836f06e60edc0b9816f03122da401a8057195a251404f808916c22d1434b916d05160a349f78b22995b13a427f4cab994a)))) (q (q (ReplayFast.packedGroup 6 0xdf49d04a31800e36546e6838706ea05ec1be81b10366184412986bd00ea1c9414095231a7a53a44d58a310132346a9d0c2812a4612fa6cace07039236540d98dcd070e05f41ba817b070605fc68081fb03ee07b412993a1080e009c01b807d05da492c6a88ad7157a036c58453a19c1e1c049e78e031b1618ec9ea861f27414f3e2178e02a70b101c25a524ba70a34026cac38706fa05fc9258d950502031a6cad24b1b2a4f3aa75c5950b16160c2c88d05046e4d1a9e7c4b11c05492e6e6952724954b3e69b82611b79492e6e68d0106fa0e1c13f8375259e094c9c28b069caf4bd425d4d958b2a162c20684b7249610341ba8387259e094c70381c91b9a34049758e571b2a10bc7074d959b2a02040974d9582fa05fc013951b02fe365438080c70dba257a72bc00706ea0e1c96782531cad492e925860f06ea0e1c9678253000e18042ca8583091e1af41be946d2a454e1611b8d8aa4971654206924aa59f07242ca817d0b1605fc0d88039004e101c25b8e0703924b3c6e64991932226f40ca89eca59f05fc0be81b10072009c20385950b16031c25a86dd12c61c041038e0ea59306c401c8026a56b0e1c1be817f018e339e2588280999705ec4e589a7032a25fa49bc2530d79110e20692ea8393110c6738cd7126e389c0248d7d1b9a34240e48e0f0b2a162c25a92b5259636d40f78ccb1fa94ad60e48e0f000e10ac91a5285a59636b2673cce7199d48d6313920a99cf001c0e48443126e383c3138ce7085610c491a8e3524171c3490552358b2a162c9424ce79a02072422189371c1e001c2ca838706ea160c67381b904a6123c70192f52776385a673c443039224dc70780070b2a0e1c1ba858b0b0616446738253268e4eec6cd8e57a42a4bd2673c9371c0600ac02492350392383c0f7924f1b59332e9678d5c926f0724707893703f2001c31389370cb6332c21592b51c45336e705843b1c0d332e0038ccb0e42388a665ce230886332c09784490b2a160c247817f02fa101c49b81b3004e00a40038deb259201cc40791db03de0e1c1ba82531b161afc9de87b71c35332e09784490b2a110c2c1848f000e24dc1c383751996336c72b8cef0f1e339c0f787b704a61afa964cdeb02b6382a95ac7210ced395e3908cee9bff01bc91d88b4926f24dc20384430b2a0e1c2c5837d0b0605fc2478dff0502031c25d4839808e20e445a4dff800e189c1c3817d06ea05fc33e870d0d7a094c0d891d2888707242218e0e99d705f40bd803f05ca05a408144439bfe0e1c221837519d6094c72b8d58a38333ec6e08db1111a348a72bc1b102fa05fc20391d29c57365c33b4dff86ea0e1c675825308860df4a9181ef050135f60158d0099d7110c0038ceb099e1c8c313838706fa35f4a4682809887310c5ee81991815364e1f18dfe9afb110c0038ceb099e1c8c31395231ab2193433b4d598b2a162c25f4d359a6a3564586828f16b535661468291162d34d65838d35165534ee8e086ba9a6b0a4c5904ceb8b0634d42c88ceb089e13f269ac0070e461afc3db8e229a1718fc91b4ceb800e1c8c5e5c6270d7a181433b40bd809602f2221c0070e22110c5e5893699bf380c21a8e0a997700bc0158cf69797189c03a8649099e19da49bc1c91c1d110e0e48e0f17960724003871106ea0e1c129862f088632ec49b849f0c92001c6878d0b1c56395c01592c89977001c1ba838704a624dc2c8853b0b16192431787110cfa0df42c1867703de133c35c8cb927561f5a65cc38706fa1bb4253827e926f19246e680070cfa1c441ba838704a605fc0be81b106fa08140f781c5004e129c13f89630dda24dc3e7829107ee250a5e5c1c9000e1c441ba838704a618bc2218cb919be127c5e581ef19852f2e66986471796336c1028ccb104633ac65d8cee9797192468744438856482c70741c98392110c5e58c67999e10dc42d4bcb972a0722221c1c908862e56667843d1c0d110e0e48dcd0886333c21b8d011c06385c25086f91b1634ac11b93d510ae54a2221c1c90886333a587c099160d110e6e6838706fa10dc6808e171c0618dc25082851a56021c02180bd1b5a07aca7541c9999e34040158e511796333c6e69501172a2c3c680817f02fa06c40e48407004e00fc1c3837d0942474469a880d22ba2084705844318ce34ec02188ff1b82196c8f191d70a123562633c6f918ce09946954d599a7635646be88ff019204dc6e0811705f2079a69ac02b00e64f3403781331a6a01149e38d1c97972e5442d8ccf16a754cc6804b0f972a37346678b0f0df24f3c67b8d15005e127ca838d04961f2e546e68ccf2a022f2ca9c9385161e2d4c6c94bcb9a1633dc30f8b0f1a0a18ec02492b4961f127c5874b959a02197c5ca8ba988b604ba5cad5011c16373466793cf1c0e1c040bf817d0362101c013803f0b2a160c24781c9000e05ec6a89531172a18bc0e286bd0c0a157c2a98428972b2f2c5ca81c501322ea2a98c133026e54da9e7cdcd199e5404a9993851b1654c45a941c9999e34040e49534a70b197c2ca858b0b0616449a393e7279e011c02180451c6a36c46978d71270a0c6410d553d9c0654e69e98d8aaa6b00ac728d5071c0507266678dcd2a0234040be85830b2205fc20381c916a6364c0d88027007e13fa5a9d3e7279e010c72884b11a6907266e68ccf1a02) (ReplayFast.packedGroup 6 0x25c69f829719f636c49dd8dc0852f001c031805f012e002469f82971afa18f4003804100de20348ae932f08be098c91b8dd088bf18f491b8e34852f001c0208ddb1a1a36f472e802b1bfd025e03184a7000e018c02f80091032025c7178d0d1b7a00ac96540978012018c40c80070082025c42088131afa01ba04bc00900c620645a9800900c61c4440c80971c26001c02e805f1b6235c446e8e3b0ca2363c71f4097800e017402f804104ba025c7178db111d24cba04bc0070082100404b8d0d1b7a00ac32393b0812f001c020806b02f6206c474932f1b4e33ec6b193e70e0200ac6c1895d15d22d9c037821908be20344088ceb10b2352c14b80c9012d23a600380411082204c0378073005654fa40dcd091b6a00aca92932e9033206472184371c4d1c46709870f0e22001c031805d00be0024020806b1c7e206c015802d1976343467a8cfb19e610dc31d923d19fe33ac446c45f025d206e003800900c6017c709870f1c7e206c69892cb1b79018e00480631c051ff633e801900360dd42c1838380d2363c1ff40698b160df41c185910e8a1edc3eb4063800e010403484370c76223403193b90c7610dc67887fd2799223621b80070082206c0158cfd19e24aa467d481b8c7610dc91b4069800e01046ed8d0d1a6e00ac698806f101a45740348d7900c636f405dc64711ed01a67098ddb1a6e34340038d31111a397433e8041005601bc406881b242e021c6a1862f0012006400d806b0b2a0dd42c58583020a23a40348e630caa49046aa825d1b1e0ffc05d8711096d02ee33e85950b161bb435c84b7099e1dac3b4935b0175363e33e87cf0e1e1bb26aacd31008200ac037880d10364cda6a1c009000e010465d8d3f00de203c8ed8d431c5e3744a7588c91b1d350e65d80091a7e541c7074d3f9c0634c621b8e0e9a4334849698d9a8013001c0358067042a001c030806700ca01ac10c8009093e37346988d2b279a20348ae8dad11fe4f0472e4d319afa34ac7078d951b5a35b467588ff1aa221044098816801301ac00380670432018403280411b9a34fc0048d37087a34c2004c06b172a34346bc8dbd259e390c015808708760024725880d19d6205c6aa4d3f80c2019403380411a7e34346bc8d371b7a4b3ca934d3f8082019c03280611a8616542c58d3f0975350e6988d751a1236d49e6802b010e0984a8d4d3f8032384c33e862f0036194c30b806100ca019c02087012a92348c68e8cf10c7a00ac037880d1026457446888dd0cce350c30e873d1a7d55260328067279a20348ae93171b59551e2f5835d1b254f3603993cd2a7d551626784b6a38347046d3554387e61fcaaa0c0650a5d54fe09e8cf4aa7304840b749bdaa72065c0cf89bcaa7326cc0cc8a7493db27844d281a513d954de244925aa41f483c55c525d82f649724d6c17d02fe26b2a9ac3750b061afc35e862d0f79351e2ca858b1a8d54ce2ca858b1a8e001aa94c42b00dd037e31282d901bd549e01593cd010e546e004880ca2e719148b9523b84c2050c17e93ed2476074aa80cb0901322cdaa74c38706ea05ec0bf80ad016200f412a52c982fa05fc0d98067004d17de2ca858b02fe031c13a84b4821b09542ca817b0b06123405840b982fa05fc96440098356206c8ae81d703a602e42fb810d00114f4621e863d27a120662188818a7ab06646114d9382f6364c0bd9500a49716941d187b29b4b04f441c4d95887e382a6bbc545021235da451c42f1145364e6c98ad5033e2b9a6c9c1a5032e2bfa42bc857052d24de37a808083931c8c25a408184c64c1445a40078392001c041808102fa05ec0bf8937004e24ac4928cf7832a247a49bc1c9000e020c0bd8923125206544974007800e07241c3837506fa24dc67b8253038e071435181b10406365c7a6861707ea345a67bc007039205f40bf8cf7036218bc01c81cd004e0df48a48d1782f624a44978197128533de49b8dcd1b2a05ec92584d115de2b5c0cc8b1494670fd469a4937800e07246ca8dcd070e0dd40bd8937007200dc03e8253146601d467b95231a2e34546788265157e2b640ca8af09a2f05ec68b823715de4e8455e4d1782f6366c6908d4904ca060c56c4cf79b2a001c1ba8387039224dc01c8253146601d46e6837d050207dc1fa924b02f62c34577819715ad28ce6ca800714661c44392838306ea072449b8039006e18b417a838704a601f46e6837d29d20fec6c984a123a2369467b8cf31a2e345467882d904ca2c726d2cda527a9364e1ba837d02f60fec2ca83870b1612fca91828103ee364ca80cbb916b153a626c8d94a7ab05ec9cad395274f2bbc9d0c19515ad28ce003862d0c4e0dd41c381c9126e00e41298d951b9a160c35f84e30f7a179c3f6838706fa34d48e8812f1463380c70784331c1524de0be817f126e26b63008603004d24de00381c91b2a0e1c0be837502fe28c4013860f135a1c8c1038936935b34040bf817d1462009c3078007039236546e6837506fa4e8403a86bd0e4a26b40fb81ed07ee28cc6d2c2371b4928ce6c98a0c935b0e1c0bd837d0502548c69e89ad29d2026451953a19a0205fc0be8a31004e101c0e48d951b9a16541c383750b160df412981ed27aa380c6d6863b00a64e846d684a7274e34aa9eac4071b7a38bc323805327aa129c9d38d36a7ab101c2ca83870b16)) (q (ReplayFast.packedGroup 6 0x2496480010c9a3734313838702fa05ec1be817f00c601842588dad1c2e009c14082630c8227444d586770dde065c973406380de10ac70980010c9a189c61e85950b16018c25d4117827a35d2031c06f0856384c031800081b336b470b8da51ad901be70980010c4e01bc39181170c9a0362037c06f022f0544701406f8012101c964841f256a101c00492c900de011c0218d2280df0df4203800925920e1c13f8dcd02fe05f420f802703623d3408b83831a5636b46c58261005e28bc037841d101a388c8ae931d258a191470f441f822e0004709840700124b246e6804107061934313870d083e19da1c1ce171c0e05ec0bf86fb070608c405984731b5a22d4265883c870702046d641179c2600042ca858b000e485408b80610706490c72b41179b9a054400392150082006400d8e130002189c682802b00de20348ae937900be36c445a8e350cfa1c3432486b90c2e01a408b438380123734003804100360004964806500c235f41028dad1bd635b491d8d2a82a30e0c6be8150870705440178d8b1c260024134c17b02fe09440554097805e05ec0bf8d7d1b16122404b41518012384c0a89537088605442068e130002189c2c5867d0e1a09a435c848925264a1414bc17f04fa017c063426980120544709817b02fe02b435b80aa8377006c9284151881a384c0008627000e006c00c812f02a219f438686490c2e06ec02f826900d232e408b40698cfa0dd42c180690f9e0ffa134ce130002103409781510376189c33e870d0d72129c90a41bb800e00643138649003619f430b870d0b2a0e1c2c5837d037609fc37684b7099e1ff435c41bb8b2a162c0f792432a8a4bd20a8c04900de203490b915d1b9a00040a881bb246e17d431f8d151aba07bc6904151800e017c0a841bb881a470469e93ea82a34b2c14b41178b2a162c37680c5096d00260048dcc805309741724009801200a4709800104d2045c2ca858b096a0dd41be812f09aa364c0fc83f4822f193c66f8d0f022d00a600082690c9e002400580071c2616542c5815104fa12dc1c18cdf1c260004134864f0b161654005800702a209f40048627096e122403a8811046207e401e803b0052112440791db1aa2362c0dd8dea8707113c620426984d236b214bcd0b1b8109a6004800b0002384c0e7804704d2337c14b8383008a34f4224880d22ba22d40eb86471c691126014806e87071c8c00580070cfa192465c86eb02a10a5e004826919be384c000862700d60a5c22c920a85cb191c92242699c26002400081cf04d200a49658e02852f00a4023806f101a457490b88b5249e38d2134c00b0b2a162c08b8d0f0c9205d602284be822f12447014045870e0df414095228013002c00380011c2616542c5864d0012073c08b80450892310495a84ba808b193401e803b0052004400580131c26189c02241518022004c31383750b0619f438686170dda0e0c35c80a70d75011666d80471c2635446c58e0b008a4c6c41c93d9101a385c70d915d0cfa185c39e8e1f0c8a23dc2588d2a8013000400481510b22160c0058007007613fa0a8c449025d045e32686270e460366222867680c71934313939a8013002c003803b1aa236b4004804582a254c470540098016001c01d8d51000210ac32680291c26189c004939b19b500268d3850923ce4a9470f8d6d008a205c064880d1042045c0fc83011bd50006035838702f60df40048001085637347078437172a36547018269001600a401d803d18ce35446c58e1709420a1430f8d2b0086099456c953100da20e4407880d1b5a476c410865b23c646d40e091d70a120be406c81171ad900b60d8803d004d0006707800900d6384c0008407005a018c0008175081a216c7034175801200042038175259200ec01e8dcd1c2e1be437b41758012000403182971b5a4ad4023806f1b9a34f40ba42979c260a5c005925a84d354dc7094175901a45749978dac80c70004004806305ca00ec01e81751b9a1c0413484b10def362c6a8861f1c2e18dc33388cd11a2476c409920100e6205c6f58133254635b2134c701007a00ec2038e131b163544695861f008601bc407881323b623440e0866705b218e431b8e1b1c3e385c33e873d0c5a49020bac00905ca00ec0058063000205d40378073008e01140998d4b1ac64f1c0a88db882eb0024172803d00c602546c58dad008e187c40791db038223241cc881311a220348ae817527c64f449978cb70dee087c13493e485cb018c000840702fa05fc96482e50e2201bc406915d1b9a362c6d681b111fe009c0308d2a8e2305f40bf8041008e009c0d88d8285cb000420392c900d6529a031c001080e00240358e13005b00a4017802d2592362c6a8862f04a2073417282188003002403580011b9a018c014802f0e2213045d447119c2605ec0bf8297016609446c540639c2605ec0bf871100c60a5c05640638982018a388ce13007a20643888e03052e362c38093d2903300f400585950b16160c2c882311032476c4649507268d2066408880f00dd20460bf8049008e010c6d88d2f04fa031a388c17b0161117e2ca858b2a6e12d2000c0091b9a000472842978912381a000ce1302f605fc0008029005a385c37c8e032a7a354412891d90166386c244861d26d6381a04bc2510165018e0358ba88013001c004806300be) (q (ReplayFast.packedGroup 6 0x19443be4e2b83860aac12b4e278dd2009c6c994b09c3f19943cd4e1b883a116270bd17707fd37fe3a387949b8316c41d88dc09bb71d649874dd78566216a6cdc6d91b352f1e2e88bc69ba31aac4004dc18ea61f026dec5d10db20d926dcc05500ba05b2070c41d09710376070800501b936d636d84d30a4d36c62be858d092536b61bc82ec86070c0c1364d558d26087c11f40a9815235526d3c1c30425366e2e887d89b2b154c27292989b27031498c4d8f8426016410d4d8b8502218ca3c4d8383720bb26bec0f905d919be3a38d508c6703fc17640fb8cde072c31940e981d203ec013452782f6174423385b70a4e12d268ac675054a345260ac3bd077e30526bbc0f905e535d61d6838105c2094a191c3d70645352e1c08373070e352a6b8c38106e60bba6b6c1dd0511358e40388849abb11b434242bb8576009a6acc5af19fa13f26aac5b7031d354607c8d229a3b1dbc68e446b8b5e1232234c46908d608ba3a0c6570ef1149e3d291ed0b2e195c3a085270ef1351e89e8d4724c5352e8c5937d0719351e01d80ae9a87498c89e803b24f934fe1ec91be8c671d543194d3d8bfe17ec3bc4d3188124e120e0d15f038134be3a086169a5717443ea4d238abe140a690c0ff031d1b9e37386169a3b1dac30b4d1583b6020c10c4d0f8c2e343627384fc9a17020c2304d09844e4eda5a2c55f1689341626791fc9a030ecc054825899ff212c6394cb7875e32da67ec58d091933ee34895028e670a9436987328da31b4436a86168daf173425d46d38da61b5c30b4cf587965122679c3c728e533c634994b4817310bc05c4ceb873252da671c42f26d50456027811499bf0f2ca4541518c4a054214bc2971c1d32761eb8c9c99b701dc8b74cd389ca5042663c3ad1e491e8602592c48cf71e8433d48b38f4222ca4d6c29d135923462e288d090370f1c40d48178b92205a661c6511b1d32ee02993ea9973189c8674c7d875631f265bc5b3284d319e2d5948098830e5c8b64c3da2fe48325f7c6f50c7e099433c86ce975344843bf87870f0a420a187c62f061d2e561d58bee96cf16e499f4b5380ce478a517c3d323e64ca43eb49ad87b21b9c0ef91a092bb498ca5480ae91ff078402a821491d303f40c748d1879a1f2242dc3b101f21d4c178482183b64a0a40dc5c1282d20662e583d70fad205e23384d10975204632b852708511ff61d9947e8e231f948f946f78ff246da181d14d0f961f1c2b8830310e11ad61d7818a8beb0a4490f44cb8fd646ca248c3d527dd117e1e086cb05222e6a224c5670aca0f043af94970f91110e1c083710386095220fc281050a0224a25436586ca12ea1c1c6b710010d96940806109690c3e01e825103990c36187836706190d8e1b283630af10b962d7846724fd0b6602b80cb02ba04b2016c17d02fe00b2134c5210eed07262f387f082eb06540ce8ae682a30b640e040b980a64daa04bd23103ad01ee267929280df01740984045893e0a22000c00102a100a61ae82108003107c709817d02fe00a40039537000206cc013840703f602e2000c029000e0004215804525024ad40ba4045800210ac709841f0052001ca9b817f1b9a01140be8097080e11347078e07004e1c044af402980f60006000858b0b2200a4003805b00ae14c403781c91ba2359c6eb8a31272d07260008029000e0df402c838700aa09fc0e4806f00b6162c2c880570a6228c4134807726c109a66b182611a39072602d858b0b22015c2988b23164e2bc403b8d77157d01be01480071c2648d402d806e8053107c00080291b2e016c02c8055012e28c43248d58812f0b946e640299c26107c13495370002162c2c18029012e021405c84072592551c10940b99c2601140008a311b9a07247074097883e384ca9b8d468053107c92d8e1302fe05ec05586b5005100067098001080e054420f805b08964b244d68d97000e02e4022867700c702140b582128053011433b40018002333c0318029012e04bc14bd3cf1c0d025e20f80631c2654dc00383831b9a015c02c82971b6234146b8863d012d0e0e02a8d2a852f015c02c863b1a0236b46b68097810e06448b8406380c6383a014c0630b2a162c215809702a2114420f83831bb638bc0148dbd096e16542c58297096900a6221817f00a64c8469b8029018d110e02c80551b7a4c8469b441f801600d40034383aa6610ac2ca858b1b9a48ac0e442e59c0636b49908d2a839305fc0be81c9004e381c3808962839306cc9bc928102eb09747018dad01b3014c172409781b2000404b8cc319a6331c2158e13271254bc6714097812e01ec0034097812e384a06cce1302a201640038097806a0112031c00100c6115466740639c26189c031948d1c2648d40318001070e0df4140809701b2054402a8d3d02ea07241c38375160e081c12941c986ea0df4118820f146505d670980d90016117a0a8c001199d0366000800701b200d466740d99c26018c3138e2a812f16542c58cc702ea01be2ca858b00aa12fa031ce130e1a16542c581c8808b05ec0bf80ab00131abc05640019c2616542c5800100de018c004864f008a0724709806f00020024327842b23d501162158c408013384c000806f085648d403192eb1c2600240318dcd012e3564022805d01b1018e20380092592018c0238dac80c701bc2158e13080e) (ReplayFast.packedGroup 6 0x256c4ab875915ce17cc58a92cf051e087c1cd817907860ad43ce887510e6219c0c8830aa59f2e041d594b4a243256c4ab8b3b07a61f5c1a88d1d22422b9cac085f315fe0e6c58a83c9043e0a3c63e8b810f3a1d242d288b70d2649b448592cf109608d46aa526d8e921a4c84b862d212115ae2b5835106ba49b2a89ccdf28ff465467d526d97062cec5a58acd078e1d8457f88d124da39722b5c56b07f945b68ca87b28ad70aa41518b8316762c5459483990796087c57f81790b8a15ac1a894ff169515ae5c18aff02f20aa458a82a31652087c1e58b7f16760e643cf856b16960ad443d891d1c7515ae14582a905462cec57f856b075645b22b5cb8316520f2c5bf86cb162a2e04349947f0ad6544aacdc2b52ad50c461c6831104fd385e0bd85b91c2d469631391a4ab330f4c5ff55978cca04baacac6310ead334e2d98cd2a2430ea4890559388ce133c246559186a20d5c16241bbaaaa06ec30b539180aa4e440424f258c5e07323bdc1cd0c5e1232037d58f00dd023e1e987a52b1e17448f987d7011e1dea0c3c1c51e4903be05180ef030d0c8618e835e81a30c84068558f803a005c0634d2fa2ee34bc2cb41bb83760084063558d8962129c22b558b8ba2127c8f95589842608440418676ab0f0b4c1688f60ab0b1f5c1b787bc81a303443a182c4ab070314141558182ee05e45ec4c7798ee52e2abcc5b701de55e2a52c1192949558e443881aa2d745ac90f5561a8421e62a45c11329152ffe1ab8bfea8ff51fcab0909081530ecc05454818766558a474c5b30766028c4744235873208d416982c92901559e34995669ff309ac7fc557f87220b72abec105117555ee3498c40aaf302940c4530d83564c340ea557784960ac2312c625242555d62758596aae716cc93f5571a7c64702912c657244955be1bf82e4aadb0d74a65556b843e0e643fd55698b422222ab3c7490f5d55963578d009cbb0ad419b8e5ca59717ec31792caaac703cc054555f879e0d441fc42cf908e1fec167823e8ad71a4c1d089052abe15ac3d95561a34a19f4a8d555f843e0e843ce88470ff60b246aa4383876a0e0aaaec6eb2a9532260e28c88aab7157c89d5559876a0e328f1c67123c5555e129867d0c5e1ae2aaac01f0032031a2f9c3a70be5554e19b830aa81b0f0ca06553da3160e3412a953d0e86071c30b55518ba2185c68e86e50fb53226053825298ef4654a424c71991231c463b4c8986860ce4644554f85820ca2aa6c2b505b5552e14e81db2a930f548d05547888e0212aa2c4ef0e8954fe3d382c3071954f63098025058954de00e800f015954ce2d891b0aa631fc4a304d0b8abe342a257c7a30b6213942a984af0a6154be1ce8cfaaa4f06c40d98212a91b0dac159948caa4b00d4056551b8bf61bb2a83c10b2915540e3328794a9db0a8c1e89494a9d71cf43ba4e5187ae3942a6bc3cf06a20fdaa5bc64d0c2d52d62d883fea8f31d1ca3c4c71867a31c2a58d14d19bd529e140835507022082a52c2bf104109de27484e70589023e13b808ea92f40ac69d902691eb24241a288f4a91b0ca40e7826ca9170f1c3b3926f1035520643d890f0f5d34ee3168d3aa56317440908771256151fe3659092a8f306e416d5473a32a513aa25c62b04ad512609085cd2561509e27287590a6504ee15a8915122e217c433880505ba0c2c09d8796a82f00dc08154158bf61d5aa08c5a5280f50c4a4253ef8c521d5a9f5c01f002202b2373c7e1236d132e1e882a709951b8637086e6a7cf1d84a1153e58cfe12fa9f1c015001602ba9ecc021002602aa293c6eb0a4d4f4e8e5913ca7a3159c28b53cf8452027c9a453cd89121afa306c60d0c0a1de29e3c693259d4f0643688fca77719643bc53b9845253b29d8c1db04254e6e0da81b305014e5e236927ea70b4a3c3d7537d8b9e1f6a9b5d28f04854d8631786baa6b7077c14153478dc61ba430b533f8c0a1aea8efc5af23bd34162338d048d0711bc6a342e985d22d9a047c08f0d054cde3b29414a65f13942825329a80e144a990c4ed0b2d4c6e3658e66a633042ca4b52f5a32a45fa975c5d10db2119c2698364a5a71d6429c52cf874209043dad28f0f694b2e109821b00b2079a234c46907190c0e1e5885106054b2602e8126a48b0f4c92252c587a61f94a8752b7a502002c94452b58fd60fe28abc6cb0796455c66f426f8d9609ba954c46708d54a8e332870aa533195c3ba52858cb21dd2928c58f0b0213fa922c7e51b35363e04e824b1b1e009a8ecc64923b10ba61748c9aa487088c14e8254a47b015402c827ea4770474a524e3b878638ea91bc5d10fb21f5c36f8d1ca46b1fac05a523184261c841fe4d5d8d3a357430b522b85720c9a90ac00904a5482e481914d1035072e1d681caa3d7119c25f51e780ae049a8f1c66b0c2d476632587da84cf0bec13351d7883a173425a51c1806a02120e5c1cb0c520bba8dfc64b0ee946ce3328708a2ff0f2ca274e2fa56e38ba5e2c46308f9099e1e182ff04ce2f12772d0871f76050c772517180ae04b284cd099212645be32892b70ee945b61e783f8a2430f4c1fc50cf8c921bb2841c2a922913d3682690490de2412a792c0a304a53976083830a9a4316cc69047c78ec21f1a72bc3970f6139463b887da9c871d644684e3f8b621f0271dc76129ad38d626b84609c5f))))) (q (q (q (ReplayFast.packedGroup 6 0x3ff6afc8ded080e1ea42c9838b0b1216040d88ffd244a580a7fec62f0c623ff431e96058f1a37127fecffd0f1a39a2afcd5f92c0a0974b04d6091b5d582e2538db6ac1303647025605ac0e58146f656078c7618f46d956059ffa580c70a8cc31c49580e3c38e20ac0336acaffc7871b8d57f63c887851bf957ee3c38e58abf3381470c93891b5d187630e8e1ca2a30eac8a8409780a6025aafbc239242557d678384331e1157ce0258261012d57c611c8ef2abc7578c5c2869716e1578e34a869316e51956324865504290b8617093e8ab3b0144288841aa6a316bc9a88504812f18f404b51dd88ce477205ed59d2151000e00180bcab8f1bec0405507aa0e42a2aced0c3086a3b2a42ac05304c622d442a8294aa0f430c21690b6a8a7014c04052498c8e4922747ceb502823a3a98cc915120a492a98ac5af09254ade1d4818c8aff16342bf84fca46f171ca2e51858b5e13f261ec39105261a4c61e51518fda1ef2881c5a70a9e454272bd4bb0d721ea498a4d0f856a541a685c3ab0fda0fea517c4d524050d3e15c834f28a5175690e8e5689ef0aa41d39374811f0a4c1f240699772167c49289292b8e13dc2cc83ab2bce01a457687e12a2a1ef43a685d1145d01a62cf80690ec22b743ac85d5289205d2034c59f011e167c2ea84e52b8e13dc4458ae900d2166448b8805099e2b842a486650f2605d43a3855309f9222e1d587eb1ba117562cf8ae50ebe023c2cf95c71a162b5c27b806909a62ba42678ae10cca1d7c29f83ab0baa15942cc89171232201440387930f321d1c19987c10d0e33d43858ad90516222a685c59f09ee01a42698ae9099e2b84332875f0a7e571c8c287470f2623c48a6808f91a22b52034c59f2b8e13dc2cc806915ae1adca5640698b3e166427b95c72b3a2b7c1d595e70baa1e8c49289290ace15942e982312be21a1c3558ae922060b946878ae50a7e342c57687e107a648dc05a8069236e023a685c7a30d0e1aac574910305ca0eac67a8ad915ca4adc685875f157253b456e931910354ade570866521f2463c2b151039c9200043f08aed054633d456c4d0f89ee571c3d182e50b3e13dcae382312be21aac2cc959d15be0eacaf392052ba6343c33b91a70c9212e4af192b69a1f16642cf84f72b8e1754ace8adf2be22b9429f8d0f0abe05d2687c69f0756579c492892922061f843db8aed0ebe44043258d0eabe313dc2cc94acabdf0cd41f255ed915a23eaaf5c66b0e6957a61a18872a76f1a7c9db55e78d621d443e055e5879a513aaf1d18f02e955be3cf821f24e2337aaa2c3cd032552963af851a968b16cc5a24d1586aa3452451c04d1145385e1e28e16a7730d54a52415180660542061c0c3277154fe1619544a9ff0e1c000868706ea09629f9c02f1fa930fe1d08c3ea73717149f9441fa736107a43cc39710f14fee2e693faa3030f1ca7f5089875a4222826c05323013ef60328fbca02f05f4a9f4ff39fe626940d1897c9fe706640ce89769ea3148caea4f3386fa55ba795cff31e563d441318f329fe7405c8268ff2abc30e843d855dd8ba65772aefc36f065557764de89e1034a2692aedc5bd0b7e2c121edc3db0719576639587150971575e2e68530a9631614a5855d580ca10a2ae9c015001602aaae8c65b0c2d357623786d68d0b32dc0ba422d845a1a12113c617044e3572ae7d5bb1d7d0ec61d887c0a94316f4a5042e385c612fa00ec01d001e02baadec1b12b7957362dc87c0ab9716242c984b4ab930e9444555c78b3a167c5754d21875e34820bac5d302e9570e2a495c2ab8b13a409855c38a962b1a27bc59f0b362b8a15ec2bd09ed57064a784c3129103a6074913ca5cf098c97355bf84aa00f405655bbab7642e2adec1b504a956ee21b909cab731a1c00055b7847208dc787553daa7a2bbaadac5b9235202244ae55b38c5218ac17755b18b7a230a973c64125cd56be7cb9085060a3feaad6c7651f7105d60ba8abb2b57068c56a417582ea066455c55a9900a1e62ad3cb05033a2b4aad2c5b5091954ee2ff953aaab70d6c07c955aa1bb06c486e554f996e2ee2929c2b907ae0c9a6a7c5fb1a9d1d3e65b87e5177113de3a7925289e313dc27850dd8366084276bd0dd21f210dc76b5521aa42384a9ead54f27aa2fcaaa7c19f034a2f5a3b5c3d70ed6553aad1d4e9000d568657d809915a9527ea4f8adf03462b12acfd58115ed2ee65dc959d834a067c56a558589ca49fc24b853085770ebc0bd918b05760e326d3c35b1b4d405e1328261202d4136135904cab032bbc1468af09f973bfc11e8fcaaa7b52e458154b5a96a06740d38af6a96b2aec0cf8ac4a963163425f52f98a961e62967c33d158549b619f8b42a2431a5c84bc3a125f1385e2e181130325221e26292a290e70f04443944e8e7f21cca6040698d3e1ac42da84670ba24a4c25d86530c2e01a439f92252b0930ae1e083bf1855300660082dc974f4f444444875981a06545d34873a96221122f9caff15ce0654566456b9cba0ad4ab5886487ef15ac2e891f30dca1b7c8db8b3b16fe2ca48908b4b06722bfc0bc912116960f0c59d82b512ae0f4c3eb875923e61b143d285f302f60ea470b8b810f3a0e743a483f706ba2b3472e8865120a55ac3fd920d162a087434382a92a790fde5c08b3b0e920fdc84b82a9062e49b458a45f395fe) (ReplayFast.packedGroup 6 0x80470887870285104e3d487a304924d820a1ca3304020e141bf83270286104c32b8e208827101c3d487a70f4a06c430b86311c222eb43be85210f4e16243d2858f0eea14ca14cc5210ef9050e5198201070a0dfc19380510532050c7088a5d05ef10dc70241438f4e1e940a1877519d9050e17b814308250bde3d387a50eea36020a1c2fd02860bdc46b92e11c610bde3d387a5107e210417b8813255e14243be8e2088271e9c3d28412853301447468a3304020e141bf83270f4a18d414c8dbf198a35946d98dc7086e1974406921725ba106232ec143086e01ca14cc0511466080414c86511cca33b46c08e3d086e4b840a193c510810a660288e8d146608041c2837f064e197414c82fd1add0a6631a820103b2210444782990a12381420c8a5d086e384252ec05119a128ce1c2837f064e01442c4858f043204e452e86350cd61924326853914662f6473b4a339d1a0dfc1c28327146630941c4837f05021e946e98db31c6e0bfc1318bf4984b0e241bf82810f4a30946b28dc3060214445fa8c950d96324a612c7a524ae0bfc420888f2b3a35fc5fa82631ad12fd662f875f18c528ce1c4837f05020e141938dcb1b5635ac6f78df7060a14445194a5d83620e141bf832700a2086431581390f521e9c30b85890b1e101c29c838506fe0c9c6d78e210f4a297417f83051ad52976534875f14b92f661bb837f0f461e941fa87f2920f38340eaccd1086a381209cc7a70f4a46fa028c7a706fe1e941c281ed040607540288327120e4a6409c4b939726383209cc139070a0dfc19385890f4a163c298877682734cd4b03838506fe0c9c6b78daf1bda1e943c687771c3a142409c8bb789f6354a5d6c78d1ce123b6476883e972710e47044a3384c6317a483c1d50406237671087871bd9233e5dc8aff16b2065c573444ba93e2e4c225819b032a2fd2225cc2503422f6216cce010f0e39da028c0510856080c0f6837f070a0b64985832911de080c028842b05b24c2c0ea844b05b201442158203261657f40ea42d983aa0b6402848239c1210bc702444babf637ca16cc2d9084338142198e0c85b310ac01c921085331e943bb41d5840e3842028c20303fe07b4103837f070a0b648ae80511bea36fc6ee82991af6208c71881d5266a112c732832908423d42411c051040e0b640f693671b7d0756028820705b245741018df503da36fc0ff8ddd053235ec3d387a503aa34e4130804b0f42074c92b863505f228cc73241d5840e07b40ff820300a2377420382d922ba37d46df87a90b260e2c2c48581036212c472f864104c6075441182ff244a3992411c5810b1e57e214cc04f11ae0bf445a8e3103a62eb472f405185b2485c8ae820303fe07b4411829900a218f498b88cf1ade013c9d488b51a5237dc6f992b3096237ba467d3170c7a233c6b58d1f11ba360417f92c703aa35cc13184b11afd237699a924f1ae5233e31e93a911ba37f499a924f1bdd01460f6829905b2485c6b288cf2c0e36cc028924c919f0a640f68d65040636ac1c2837f064e16242c788cf0cae371c4838dbb0a66143c1808bb501063232483c44b025d233e20387a90f4e06c430b86312c09104e3ba8dc685330a6431e8412853307b40ff820305b2208c8ae87a70f4a0a64209931703b20be446789070cae28ce296877c920f485c8ae88b503b20be448387a70f4a28cc3be8651249e38da519c5090a4a10643c88e2c920f1e9c3d28df70ca21df4284852d083237ba467c2d922ba22d410188cf1a5237dc25893671bdd233e16c915d116a485c92b8d451cde12c49278e3c882707b46d74299840e07b40ff820305b2208c8ae87a90b261e9c1c585890b021e940d889070532101c32b93350a5a4c2c912877d088e18bc0e382f91b5e4c5c0ea825d1a5a0ddc1bf958d0e6a28ca14cc29900a6381214cc1ed04062edc0ff82d910463ff44678859242e0e241bf8db3009a3494209825d05020f8c14c87012c15104e6d98ce7009a349402b958f082604a2673c083025d241e0f68203120e2edc67395fe882714242094ce780a61e1c71e4bb79bde014c6d5490783da080c4838bb698bb1d1c34387ac920f0dfc1c2832911de241c4778c5d1aae37f262ec8ef05fe1e4472c4bb783da080c0ff82d9104645745db9601262e35143c38d28976f0e141bf81ed04060ca40ff82d922ba0e2473081d51b56339c5db8c5c9cc307b40ff820305b2208c7308dc704c612c47374e61870a0dfc0f68203065223bc6ab4bb791de36ec2c485810106111c6db85eb0bae05645db4d578f0e1e146f94823a2ba208c6d448ef8a464c9a411cdcb25c235a43d287871bd21e446ec93350a4a374c96d877685b307fc6e788cb040607fc0f6820706fe0e147fe8df51b7e398471880532c061d6441188ef05fe495c1948e4d1af621040b1888f2492142416c8d571bea0ddc1bf83f507c6052c5d95603840e07b410188cb1ffa3984718960301b236fab01c2071cca398471881ed1b7e1e9c3d282631cbe4afc17c91969cc3081c3d48593071616242c0858f0362101c7308e65244a4cd4afcc63109f9398610381ed03fe080c2038df50f521e9c1bf838503621d6419484210c2e18c43c18e60975b09842588d38884336fc17f838906fe194c1408e5f04c6317421080830896317c5d68e4d0a1e054c6bd82d91aad)) (q (ReplayFast.packedGroup 6 0xa5672a863b002610ac00d80bd010a080c0ff81ed20d640cc80186fd04c21e8450e883d1b4e216414a8a4c894b184c41688d9094a400c0f9903317de42f498e90c2894b20b48ae86090c264d9496344858e4612142539110890b1c8c0c4910f090a02f473084071462395421586090c2618fc53c86f52092445c10481ff03e6359483f8fe32026138c02984a522ee121c78881bf105a457490b92c724ae106c17c92c1222929e624289628e47006c01080c70e46298e25390bc8e4709740c48e55217618ec24280bd0de219e4391900300a65362391d0bb03ee07cc0f681db20d640cc7eb8a630472287492183a7075a29e419a8a4c890b134c242429586860a52242c6ef0312430c38d87310909141e31f8d52890b02f472a90b9206642f485d863b0cf212140f68d53200512160108485255654941d991ff04a9121685d90331fae08e412b8932831310ac3438e5f031212246e541898a0e06243918725222d06262048e6d090a102c3438e5f017a141c6948597094a35140c493fd125d062678880130856006c05e808502ba3de40c48183125134a630786010f460ddc1c480511c9a1aec10682528a0f39b42428e55017a101cafa8d291cca40cc0f9900300a6128c85e84a51e7e021c1358507197539962428d291cca39dc25190bc9cef1be44b14e6d8d0e397c2158dcb9b96399639290c29cc3101c2108e4c9b97183c30086b90f46372a72fc0bd080e28c4106800093233fcc4c84dcb89c635946e54e55880e4272722d15f240138e620392231fa938c61d3948e9be708dc7894d19a15610bc85c40bd880e37cc6fb842b0c12180433b84071be634646fb872b017937deadd8435087e427a6f9cd191be638c43958df71d7d38c620380bc9c03173c2cb4df7880e37d675d8dc388663b0268ccd191b8537ce203842b0c12180475d8ebf086619dc7604dcb8c1e18046e54ddd92c625ac34989329b97511c2d586b89b873afc20390ab086242726dfd3e72825360638a8d309aff16a4a344d318b9234c26bdc75f21a13596204840b0bbe17942cb4d578e5619da6a9c05304c64c0445a4d458856182430086769a3334642038ebb085a3af26a0c2b9075a517a0d6c1ad035e1fea69cc5a5280a492a699c4070812135c6924d299c1a382c8bb4d258db212d268fc7a50b9645da68cc407087610d484d4ce3806a1182040c6f9010103760c1814b01b9336682885111f190c5618a932c992b17ec30286bc9927115c09746678c3e199a646c4e523ea517262fc16122e1314e1d494c2984b0e84349859d0f652fd626193d493db0ff41fa83ab0fe126f64de89ec979319f4a8d86b8978716ac8a84bb78b12163c2978cc519da335466e82ff0a1632325d6ce371cde142c729463d9ba637a42858dd885cf18f438082e697470a2c343838906ee096468184750476314a5c8c7a30f4a1cc4aa146598e62072218dc7a70f4a196418d877483931e8c3d281c894d31e046f24a5d9cd2393c3c090d0946725ac348894e919733442188e088f17179c3c5486f99aa38dc6e98e33107f011c49b478b8f461e9439587f085ef0bdc668465da28217ca318c7a30f4a1fc22f9c1750be50a66a5a8acd16b2066c57f41eba45e336421b8e28829f1e9c3d28657053101460a78051036207ac31885371c0918765e48bc30d2e2e8a29bc7a90f4e101cae841eb80a207bc0f58ded1c221e3470e414f94ba01440f7814f1c2110662f3841787ea49ea0a7c05103d637b420b8e1d0832056c0a78bb71c19106621b863b009248ca20bc05103d61e346f642d98f4e1e9432c877280a301446d742018f4e1e9410041438f4e1e9494c405180a2050c66842018cae14843b9414384020b640a18437008e14da0a1c2010286106420b8e1d0f16383220cc143082e0b648ae88cb040207f430e84190cba10f4704465d8c7a199c6e787011c1110660a1841704021e8c3d28e051c3a1dfc7128e210bce09a41a887f485b3011c100814303fa0b6421e84371b9e4c5c45a84191c0a127c70c44199c8a38a42588d3285b3050c3d387a305b2050c0fe82011b9e1064023814303fa08046e788cb116a4c5c70c8d2d09624d9c70244198c3a011c45a93170c7a076417c86670e0210643bf87a70f4a38848cb8e18883339b472384a71a81105e3d387a305b10b9e32e866685b30b9caca420182860814708414385b2384410081430cd62f647124143836218ac175820114ba37b40a180510f521e9c30b8e050f4e1e946d78647082e38843b987750a12149417c8907258e4aeca9644179b5e191c1bf83850eb24b3417f83291082223c3d28a6900921d7c712841917b210c43958e08882714943b942eb8f521e9c20394b685b3014466880510cbe08646f6814303621e443c3878d146618c417582d90f52164c1c585890b0238847028349880e4892175c61b1c4a3854393841285b3050c028865f043237b43c887870f1a28cc3d387a32b2a0bac0e182c71b5e10dc024863b24a21e1c16c936908260d2216cc63b0f4a0b6429284170eed0d26928859306ee16043d187a50fe21fcc2e985e70a9e156c2ae83dd227a1234058834905f20cfc3bb8d1917210d26963883f10de05541a44a338f4e1e8c3d2861d1caa39c47398dc50a4a4c7402387731cda195c71c8ce31c8e1cc40e4465d808e4c420a1cded1466) (q (ReplayFast.packedGroup 6 0x25c45198d7b12a90c4609789630c1e180435c894f146613143329104858b1804304855b0ced09d6028825484e3182430786ed12b639b47308a3f0752463a0b3c61b03ee4642012c6090c1e1bb40b3857b0b92256c259858b0f46009430980211cda0edc64d8d47044609c43fb83d1053e4644188838d05be0b12138d461147d059e3d186090c1e1bb403a8407081212dc54f8275142a45dc2d58f1080eb182430786ed017a180425182710bce13542f084d102ce1e8c8bb8375236201d4a308d1682cf17842f386090c02101c50e8ffd22ee059c33b8ff282cf0ddc1c286090036004c309808502d6059c0b18557231e44f441087730e3e29f452b87611c413ff630786010d72384c68b94611bb93366204840b09e613c466c427192b6128c304860f0dda02f401286131fc60f447368e6102f60ea47fe83f907f6543c749816904e20b148e7913c9ffb256c7368a9f0fe13fce17b8e109fc728fc4ad4f7980a20e241bb829f04a902f614a895b1ef202f4730840b168928fe51f89429f1b0a7c30d448f8c1e180420493d9091e12542da86ba9ef30a54788ce6d12b539de5a28e6d925206644974e6b87520fd2732c39719f5398649789f1833a248a4dfc9f1033226fa72ac5d1080e006c2048021245212d2699c4371d7934962d992fa8e231c4451fc19f125d1f763a78d9a8e233954203801b081200842e886d9097e3494699871109a629b4538804d0b3614ec06389e1236e16fc3ee874f0bb229ec51f942f117d1aae35592b89cbf22242a594389cab13046924e4d86960fe2692c4070812174469249b98b3e166c4dc4e39996e1d5a701c3a9292937463b090d092bb16e41db92b91ba225726e5c65f0f35262e2da898a92bb1ab44ae4da78fd61ab4a8a4d81846e06126b2c0d726b9355e1db87569aa70edc0c74d4586964e0a694c5b30a092a561d28a949a3333ec348890b113e11ea66cc5b10a09324e3af919311a1323619c8cf297bf0e5ca434a9f8f4605ec2dc91768887110c6634a9585720d2c1784a8985720d2c1e7832692fb25dc4f081a112f92a167128e2322ed2a068f785d8931710245ef4295817a2a0427082951b0217c24bbc977131606544d949778336065c4bb4a81852a18243008a310ced29e6376931a949b16a426892029463135493a4a1d95022a1430786010812102c54486b90d22384c7358596942b006c009925b000d1cc60bd85ad1a3d1c8e30786011afe450435d44a5894a2a5434b8a1c894b1a443498a14852b01342038c9309aa02f20c4ccd9207d02f6097804d94f2129405e842b0c121804026820d149a1cc2026c04d031210cc14a8a791c22101c5188d650e4529e6026854912b529d61d3942c83130a540c4842b0c12180420386770e5642a2242c4a71e7506260c48295080e28c4702848514f229d46b290a894f315240264485880e004c215801b017a0134042909f06ba1e442424a0386b2572230dc3d1245912960c48942852b013414a8407094a426c0c4804d017a10ac107820d205e186c2eb90a31286256c37d92d712c51cc696b86768c3718044a1935907f912962039507009a10b46a28721215e1c5485886ef017a08348188189040e07ec71c9001047221520c4c04d14f210b40c48295017a083c834820d07c640c20c4c04d14f210cc5018407031228c47088d65094a121430d8731153d186e5018407031228c40268a790866384430d4189885606245014a9f87c640d253cc4071406380c7028a791aca2a7c83384a5809a02f4215801b002602140b0816509492a7e2038a7914062a7c39883e3205d2a7e53c84071c063814501861b87ba10ac30d4a79880e02f40268295041a40bc10783e320cd186e6b284e30812102c3fb87f90ba216d42cb44a58c3615242524a4d841e02f2501c04d017a280c10787229407013405e907507c640ec10687238e4610cc8654723880e42a238fc929032e24ba30dc543009912962038c8d153d121e31195f6890b1214219906c890b101c8334295880e0a5484f843921350a56219842d2159013605e84071caa013468c820d03f640cc80182952a0e1bbc68c87150e4242f498190ba852b39540268d451a310136861804d0856062630486011aad013685c804d090a062472a80bd0c763cfc85d84a50e3e400c0f99033052a395405e804d0c76121479f81892176186c2438fd7094a1c7c80181f720d639842038a310856180400d80130c2620c40de9201058e0b4c7b790bf21861d5c6b2808503ee03cca6589bc8e3f1bbc38f903304c24c143d0471f8e3e0aac15290bd04d6280a252ce55017a01342428f3f031242ec2438fd7080e004c0108231047a57d426980ae890f18ec0ff81ed2066400c3d0883d052b236c5f790bd0e36430a026c4851caa02f42158601080e006c0098021010a42e431d8f3f009a08c414a8fd703fe07b40e6903320064eb4afa80af271a4f6214ac04d0462062472a90b92176121479f8e61080e28c405e80130812102c0108239047a40ccafa81f3015e400c2438597094642f4378867904d64b5446f8cba809b395424290b91e7e01340c490bb0c76004c215801b017a021414a8fd70e4623244169217083639540c490bb017a142425290c10a223e8c0b0878720d51c8e79f800500663dbc0ae81651f4641ac0c8811513e2400c37e81f32065) (ReplayFast.packedGroup 6 0xe141bf92a5066221bc6d788cb009e39bc676802f1b49232e9528d6e809f06a40278ce50d8f00bc8b9404f8c8a013c18281d910861e941318a2b1452318c175875b0c3219c42fc86c718c121be1c2837f066201446ce8fd51b0a368c6b082630df60c145148c610ce20baa31ec0511b5e38546688d8d1c3208e441f461d9c4a1874107878b10de232c097461d9c4a1ea41c4858906fe16043d187a50416187438a86490fe21bb413f84a70bd5187602883891c4a256c437820b06ee1e943d185810b121ea44b58255041e163c29785930f4e25f425a872b0fe21fcc526835706ba4fbc4838a5d0c3a262c65093890c79262e6dd8157198925f6028838906ee09542c785890a5e37846728e53175a25f421a8c4892fb01446ce82391ccd21be4ad8db31c7a191443780511b221ea41c483770b1216043d187a5041e082c66a8dd3005e011c4b58e330c4608e4909882d22ba075c45a825d1c6e1c54867496b8c4e1c843f886bb0d72094c24485ea90df36cc3d487a30f1638a4107820b19aa374c023886f0c4e1c849ac86bb1c6e08c4ae3486f9c52374c0288d9107120ddc12a8e330dfe08e44378715162d256e2c4858f0272256c18e853112d636cc6b980511b221e8c3d2820f04160d4466a8dd30fe600bc09e8715107238da4b5c78b12b6142409c82f9025e25ac4b8c64700a62f824b5cdb70862083c662495b8f4e1e94325877292ab10dc097494f885e04ba209c7a706fe1e941c28329064e192c209449380a21e9c1bb87a3070a124c9f74949806e015c0ae8084902f17ec3b9452789a2119c2e486eb23da149c40b84b50ede1dc40628428928713942a784fc84b3004c12c82550112474a497c3d326f91c7e1c0837305d909d613a8c4317c6065c60646138f461e943f94601802618bc9e5402d802600b400344b3801e4a8214bc0130ed61b8213ac2750332067c5ee427597a2069460540bd817a2f440d18b96817b06640ce8b8a802702f438f8013017b32dc13a86010c26062c6ab80bc8027004c13a89b309660a5a494c4c91502337a491c3d70fb10c461e783108fa30d2c8f047318b7a337a391cf371ff2418238bc3d1053e4682388c6091e691af6899901f04c6418a304cff704d6417a2c1c3a7231d1296540949088130abca6b44078fc247ca188c34b2769004e13a80130622256a162c3cb2add0a56444853f287109d600982c4809b08f411b904480371a5467a40138026101c2048295003617742f384b4804b0e2413a401b80260a542038409003617849c34021885e10f475d401b852a006c2ed8a84803734c4009c021004a256c02685ad17aa004c012895b009a1cc43048a7d0b5a05ec00d917700a20e241bb858300421b14252871d0e1e09546bf89e1141a29c4a82860fa32a52e2252c02512b601342d6817b003638948bb40138c1200944ad804d0b5a05ec00d9177094a0084270801314d91826304819b125d18262528922803700942e4895a80270084203801b00261c5c0428ff28b0700944ad804d0b5a0a540108583076e1fa4a1e913c8b07129453d899b033627da252c025052f0a5c4ad404d804200944ad804d08171fbca7142978aba0a52026c02512b60a542ae8722804b1b140128297094a160c2de840b129e250c2cd83c10f96069c0d2891b124624a445085d90a7601345a289488b0739b4a888e608af70d4c8c844a5804a5704497840b1cee27c2249c4fb05d90a5e010871112e109c61d28d44817b102c0798d28804b009401084091cda02f49e1870f216d02f62698020804b1024260846b004a008435786870982262c38886c5017a16dc4b8896b04e22454482859d0f660e741d08a09139e45a44f842718b7a008436295050f960f2c36e89d2817b27244e289a9134a16741d08075a2da5412012c0210e261c3c34384c113161c444b581810ba6492c0cc95dd1322240c1fe89fd06a64534a4889da8043008401280bd00ea130413885a71a3d09c639886090c02101c2c192fd0e46158433b8297025d01d64aa8f108043009405e857b00ea183c35e8fe30f4a1cc42e58271004216a42f084a5215d008600980210156124a138c5ab04e20dd48d846bd8c1e01d42bd8025017a1f4435e85e3126716c43fc46bd8f4a45dc0bd8e130d7a12943ef89bc8d7b05ec204848d0bce26f2307c0750af6183c30086bb0d7a3f8c01284d11945124e30786010d7610248bb8493094a384a03ac955004a25f43e787e70fc215ec30786010d76256c05e853b0d8a4f644df84a521a201d449989b912d63094485890d100e228438185d91252253c3bf856f0132425a252c4a5155e288c34a8a9a92fb25f44aa857b142a3c4405e80250f4a33642d895150c1e54d49ec91d4942b25542bd80250c1e180435d8e6d12b6169c68f8ddd1c2526fe204931492fb1744012495592aa00924bbc357198e0aa46ba457b804a25542bd496396ce13ec64d495582f61e946924821ab220e32391c97712fa26922bdc025017a3c442bd82a9091d15ee68b8d1f0bc23952259c1a51285123e1d3942884e316ac68f4075937e256a012c02500ea02f4138848f0aba256a247ca3f062354447364271881209c4ad286b7091e2a7c2e482c59cc2256a138c923125e39840ca895b0e4624a2012c6090c1e01d405e86010c26009435c8271058a0c442aa877312c6)))) (q (q (ReplayFast.packedGroup 6 0x7d4038878b0c26104c24987f1055204e403580b91bf237147388e6905fe2d345a78693161502e624980b900a20e141bb82ef017a37f416981550aba2b0205ec02f0f0636ac6f891731ad64a948268dee817301446c48da10f06368a038c07100a23632038c12f120e38440408e25009e07d439680510f520e241bb858906fe16043d187a5070a19349df82ef0fe61fc403882a31bda17ac2508e1d1c3236bc69682d304d62c72040ce11009e38943d487a701022f6400990dd23c502067088e25009e0dfc1bb83f501023894027837f06ee0fd430987a30f4a1fd43c580b9253a4d2a05cc7150f16572a040c5890b021e8c3d287f324f61cac2f5406b8c4e018e39086ba809f013c708804f00a20a6c14581f700c601ac10a4073810a00dc0c740638102013c14d81f701723894031849f03ee0a6c3d385890f46163c02d8143035201cc0b0816b0a6610a417385fb017a0d643ab40bd9c4a018c14d81f7017901ce145838906fe127c140807282873894031814306a20b9a05ec28b07120dfc24f82810b02163c0e481a900e60594280407380b60a2c028838906ee16043d187a52382094c93180bd05ee1fcc392807327290bde3f78b0115d2065456740bd87120a2c1bb805104a61e8c3d287f1017a1c9403941c980b60a2c028838906ee16040e485e702d61c9493d91c104aa01cc8d580bd817a21d45f141a98df23862040ce2500c60a6c145812f099a07dc17b831908660c6c0d48ced1b8e3964737816b08ea014c04041a99c4a018c17b812f053607dc14584cd063210cc18d87a50c3a1ddc0d48525084106a6145838906fe0a042c4858f0a6207242f386ef0e4a49ec1ee81a902d638646d78053116a20f446d93911c2a2fbc696461d9c4a018c09784210bce0d4493d41a9998a33940d4885486371e9c2c487a50b1e1c6c0e48e59232e499498e43198f4e16243d2858f19aa38f418c871b232e4c740e4926486330c6c6d9828b071216241bf87a50b1e0a0471b826306321ddc30e8b9f02c205ac298461d8a9a38b42f38c31033a301a18cc35106aa30b45cf819b180d0bde712806305360a2c09784cd03ee581c028838906fe1e9417b8daf0632364430f831b0c3a1c6c39282811c6e38cc33c8263186628043b0875b261918760e487851c590c6e0288d910f4608e411b8e331a0e1c949e643198eb20a6c0318e250b12163c18c84210392179c0b5831a899b0ddc01287250392108223ac5890b1e10840e485e706371c942b180730a72015c8e043199c4a018c14d81f71b5e199421081c90bce1c6c93d83dd10aa38620fbce2500c60a6c145831903ee11d218cc31b071216241bf858f16a647448da831906a214cc2f3927a88eb0bdc097429b8536373a175c43f025d0b9e3d187a516d649ea14dce251722018e097804f1c22018c6e782091c1210f46684201904638420d4c051198208e467040b98516014410a407380a201cc1758d9880e708e411b8d1280c7013c7088e091c4a013c0d4870100a2363430f8073046208dc68180b91b5e018c668843d005e0b9a031cdaf00a2363430f83770b0200d403195f31a5a0154042928902ca44f2031c03500a20a2c4118b9300b6018a05cc09703ee334204bc43d025d01ce0288d8d0e02025c668843d005e2324418883510b22294409829b00e6069c266409787120a2c1bb80510402094c6c6861f0e0200d404b8e1903ee36bc05c8e0500b6018c5c9812e812f0e24145837700a2094c387847503ee025a23ac7a90b121e8c3d286ed1792194c94980552501025e6d780511b1a187c145838906fe097413f84b11c0a208c04b42018e020a2c3d4838906fe1e941008cd108ea208c30e86530e1e12c437681f704fd18760fb8e1905160e241bf8daf0502098c583447585160e241bf8c4d0e1e07dc70c8daf0502098c617420180a2363421e802f189a232438791db1c32233431b866683530a2c0278e2500a20e242c983770b021e8c3d28255091a38246c68e111c2a1c040d48623047208046278c51188e284434584751a06187410a8cd1063600bc71088c90c721d6c401461d83ee18f2100c61d0bf638440288e151c121c042c08593091a0e24145837704aa10f44118b9319a208047a88e211ade18e432a8d2d09624aac39a8ba28cab064405f81f71b5d187670880511b1a385411c86231c121c0414587a70f461e9432a843d10462e4c30e8cd11c3a016c3ab82c7037a20c442c829b07ba49ec3f9854f254e1cd232ac0131c2201446c68e150472188c70487010b02164c246838905160ddc12a87a90f4e311c6268a0f08ea1cd430b86551a06490431ed2ab1b5e57cc696461d90462e4c100877f1c41013e0fc804e85d708ec67c404f9c4a1ea41c4837f0b021e8c3d2858f0c3a1934038804f0e561e2c9df84fc80e3193425887150dda1fcc151827e809f013c02887a907120ddc2c485810f461e94107820b12d618f4105820f00a21e946ec8da91baa361c6f08cc91bbe1904023843b005e19e431193b31a4e01848d38071261637a4363886f0f021d846f28a8b0c520baa437c1ab03b22964648883b0eb6231a363c20b0f4e1e8c1a693ef14d101c60288d87005e011c6ec85890b1e14cc6b48139028a0be49a68070809f01441c4837f04024a94107820b0502013c6d48d871bd235a43638cc8809f) (ReplayFast.packedGroup 6 0x1d5c3d2860b11b62aac1a8877514be1d8473840b380520ddc1fd80ab2292180c01487a30b26160430887ef0d7602cc3c284d1091902ce30186150f461d5c4668e6881574524301861500521e8c3ab8611143e1e446f28e7301561fbc35d8a1b1cd21a4437f8a1309a2391a055d1490c06185401487a30eae1e4450f87a5144a39cc0278a0514321fc42ce85bd0cea2224a93890306a24534a098a0a80c70d5ca934029805206d40db83ab0eb500a6301861500c600a416b893101660e941d483ef02d61d5c00881b1003e02ac24a8687002200643c589070d2623741078739010a11442814907938206544f9416b86ba0b5a059c93105ae00a40318603002206d400c8615036e007c1c6859102f6001c0598357092a1d5c483816b2611241e0d886030c2a1d5c0bd84950032008c4ad8351024e1e2c48382391a9204d46af49079a9a04d46b3475b920e0e3224ac0110046059408142d78052018c343860b0c06004400f83f507521d6c50f952705ae286c348849514250b5e1d28a05143e0ea44d39527036606d40db83fd25ae1f9438a8a192306289414089030b7a27fc8a683cb29221f2416b8a0a8eb71d6c1fa47858f0a2ab434a8a968f0b1a5c3498a908eb7018c1d283a90c2a549c9f78784815702ac3ad4785802206c400f80ab119a1d6a24ac67708a602ac24a475b8eb608f411d8fcc8eb73bd411c8f008053018c3ad896b07fa0ea41d286030022008c30a81b10052481c3ab87850f221e2c4be8f5d04723d8a4bec97d0472052474e497d82923ab23c2c1b120ca3fb43c28f7c92d71d6c1fd495b804605ec00881030362378c6ad8d9f0f0b08e43c2475b80c606d40db895b071a256c1fa817b00220064011914900520d449038ccb024e32f44b989970eb626244c289790fca50444ce495b87de4372031c00123160e941d4838f00c6180c00880230c2a06c400f80ab124a24e4498835d240e247c3ab88cd01b63bbc7ad82371ec1018e008801f07fa02ac49289672496243440485a5126224e430886030c2a06c4a93806327de25ac466895a92d73f3c81382371e09256e82d8feb05a23602014c1b3036200a2483c0110032007c0bd80ab000d23be0da81b7074e56f4adc838c91bb292c3a48aac91b729243a48aa8919b259c3a489388c7b16a431e48cb919605340ab81591d05232e4658eb502963a22465c15502923d9a0a0c141119604f40a48f569197050474481351d2d05060a6815702823a0245ac155027a3e5a452c3a7002206d40d8801f055a4854ade48758b5a28ba437c5a9269d2166308860322820ecc35c95bc85c714a41714855836606dc96c48318022007c055838327d5208e49f8803832e24922f4c5c909aa17a23fec2630f991efe0bd87a3076e462a18bc6030c2a0c5c3d18e38862f05ec3018011036a00640db801f05760e341db83168f2328143a48a1e8f1726143a489968f0b28144bf80db134d1c6e0bd871a8eb7264c34989968e670dbc193471b879e0ea48c546e1856a554a300c3d504460a140bd83b3071a0afc1608601013a028c01346df8db61f6a369c75327451b465c1876116951b1e36390810f02423a363c7830f12446a34ed5e316222c5c3488b1885373e2481c9021176a40ca012c05107120094129870f05351a2e00a800b015901ee2e6841d00f5199e08983390eca0f148b3465b81f2440a32cc6b71a0108ae11593b68cab0e44af446538dd611fa328c3d105464522040c0810fad18f62e484d10bdd18e61db85b901fa519231bc41d2bad1806111827f2312180412946238b961f9c1e987d68c3b1bac69f461789ca4a7a309c5cb0b561f5c04087d88bef1d241a185d48b1316b4a7a45378dca1b7c03844cd848a093c1c6449380860554036430186020bf47fb44759f220bfc7bf407f8bee4de203cc07f00f2009a210c0890076004a040c651236219f4040441f808600ac03644198b8e4cea009c01322a503a600980e8844f004c11342bb80260aea20bc0132aa1104e009934687ff004c370437f80261b42195c0131b1d0c6e0098d928633004c71342f78026352a173c0131a390a6e009841e84e7004c3fe420180261a720fbc0130da507ae009873283ab004c8e141c9802652f20d4c0132389063e009946e829f004c92f4143802647e205ec0130f7d020600983fe80e3004c30b40278026009a027ce25009e01c404080bd025e053c32c8142829f197c028837f070a208c0a7930b065223bc10b414f90460dfc1c28327029e237205ec12f1c4a013c0388081017a063c0f9865903d5063e712804f00e202041bb837f0832197c05e82008287389404085e7009e0ddc1bf8416817b0e145a9852106fe196c7a8832b236a1e8c3d2814300ce197c05e80510b02163c10d8139a5e2141205ec38516a614841bf865b1ea20cac8da81b30a6e1e8c3d2862d017a04e40a1c2a3054a1fca09cc38906fe474439a8bd8817b0e145a9852106fe196c7a8832b236a1b741398bd8810301c40278e0d0f2237b2038ce110102083403840b9817202f461b8691187102f634b869318fd02e66408c3b0d2a3212038ce111c4a0204027807101723374666872d06fe0e140fa80bd19d24efc325864d065207545db40bd99ba1e3c66640b9999a124c0fa8ce9082604e43c18cec80e3384471280810e5a013c3d487a30f4a)) (q (ReplayFast.packedGroup 6 0x94c008801f001256f2012c3d1004a182230dc06312620a2c42c815f0c3624d2167c2ed1459018e031893082d70ed435e406380c624fc031879102d61ff41678957034a471c49247fda9ca0bb23c8c791127d05ae031828b02d602ac42c815e82d7018c24a81b303620a2c0af83b30b5a56f489e8721127e24ac0cd9527042a059448f415f90460bb44ee4063836a06c414583a72b7a094c0af86ad0d5e0a2c34380010f7e09740d98011003e02b43fe896712da252c49e85a11006555449587d302d61c34a828915120a018c46687ac90071fbc4ab9491122a241465b888912711ff614594f082bf0e9c14595bd0d0e00043df80ab10b2259c492924b12064534a78895f02be25b23e9c28b02d63d54130901c8f7f06d40db87a507a60e323c8c29112bd1e2e3d195588c3709740d987170c12186c027842b096206ccb04478587b20e321b6c35b06d91d6e308860b07a6498238dc2b52915057e71d893c815702ac49f871b05d902ae38d8925125602ac0cc895681571c6c3f6883101562e54343892b075624943d1860b036a18540db875b12da1e1448f941f127a1dd43b08e75071a0f44aaa815f12691e160ca892a8eb724ac3838cf682bf0f2412e895f0c22182c3e185c50d961bb478d8b9b1eaa060c260819503223dec2f8891f02be3f0a38dc95f0f46184430586150f7e1d6c38d83d307a224f44b689350dda1b2c3c289570fda1dd489a4785925644fc0ce891e8eb724fc49583b70336062c48f4739a282252a388c335056a55fa35ec6ad2b7918261e8829f11dd17a62c684a90a5d15c62aa8a2e815706d40d8828b0ae202ac1da82528ae306d40d883ab04a600a22b5cc9b0b562d9c27d85ec892b24ac4ab819f127d12361dc918a88eb136494e445381323e0a226c55d250d0fee262812e87df1574526436d836e06c46be42ed85da065c49543018b962da2176c80313410b5e94385a7281d0b3e48f81a712ad09be2a387650f2d08ce3ef8b668327182c30181b3002200640d880850cee0852088c5b91aa502ae49f89310526257a014c02907a602ac4b640c786b235f2055c0ab06ae031a06dc0db022211d47c34111860a0c047f740dba05a0c047c840c7836200a41b780ab036e0bb4177874701b60ee4031865f022203fc07c80c70cea064c4f989791342278c3b0833f0a9a53e20c9c5c50ec21f2448a8917120a20143ca833f132e25fc4b983a122c5031e01480ab0c06437403183d107a618443058019003e031a088d0dd0156018c01483d107a6184430586030032007ca6580c78dda19dc2268453018e12e206dc0ab00520f3c1b781b7036227641ab82ed01fe03e44d78195131102ae01483cf127a036c3d580ab00520f441e783d30c16180c30a87750eae064c0888a2706721d8484a83e9226d04460c986030c2a036c3d581110eae02ac014861507a60f3c305877503661d8489b86bd07d21c54a9341118222036c3d580ab00520f441e783d30c22182c30186150dda1dd43ab8233144a28ec1478ab08467184430187ab0d7608cc4ff8a370d263742119c1b30ec21af2088c0db0f5602ac01483cf07a6182c30186150eea1d5c83181b31fea0064011830505fe3e3c815835d024d036e055802907a20f3c1e983b90032008c08889cb13e627544fc89d913a2087c15a83990466049c4bc833704de1d84167885d05ba035c06d8c9b13410b3e3cf914d10c621c418485710ff909be1e789d9066e0f4c4fc879f056a0ee430586150eea1d846f38f9110e204d49f041118222064e01483d312d90446055802907a2044413789ff032628e2137c11100520f3c1dc893d0f3e05e449c8931123e1d842b5411180520f3c49e861500520f4c1e7860b0eea05e42e2826f07a2006400f80c70f3e0ee41ee81b3127224c43b08339056a55ac48a88651c761f3418583090d8a0444973871084df00a41e88a390467182c30181b303620d74a65958883270f3c1e88a29144e0ad41dc8983020e0cdc0c988652345064e1e783d114520cdc15a839910be0b7406b80db193626aa0b5c6c50e4609941318f2c81571d1c01483cf07a60ee41b7860b0c0606cc0d888cd178602ac5128a051396282c50c87612922245c2d888670f7a39743f583e92b1225fa055c747119a00a41b78e3f119a185401483d3079e182c3ba86870e8e0dbca5f83d3079e0f443a38bc301560ee4308860b03661fac1f487d302d6294c5338ab113f228ec1cc82b506720a3c0bc85bf043e40b47f790291b920db413583051056064a0b5c79f0b7a05ac5308a3d13b228a41478cdf073205e410f82cf122905ae2de81b10ec2524448c885304660ce46fd816a846706cc5138a4b043e0a3c304826e82d71d841cc8339230240b41198fd081572aac4f58a5f146a02ac52440b38ab617a2055c39902f2171410f91808053452401487a30156293c3d28ab50c0618543ab8377009e0fd419985810b1e141427e81690aa20d444cb8aa31a1e2992055c0292292180c30a87a30eae1e9470e874914a600a48a486030c2a1e8c3ab80ab06ee0fec3d280b30fe238743a483f502d616741d0804f0b02163c2de82d70e920e8402785930b020fbc34b8a4108a3137424643ef8e921ecc481914d28260d4451e42d7836606d4343870f0f660a0448184fd144e45342a8917f148905ae30186150f46) (q (ReplayFast.packedGroup 6 0x229489f892092231d6c4c74613880a100c30946bb924a1aec49a892d1222066c4cc4911925624d449286bb125a244433283bf194a29441a191c714421a54149808f1ac61c2a49ac911130a25ba498c6870e8e25e2495c601025d1aee20186ba924b18041fd491f8aba267a488c8a51259236e2628946919b15340c5897a8c07100c30148a5832e249a43cc49f21ad018e1ec806290b315544c985f110ab16ac3f947d98a8e1d6a35dc3970b421aea3dfc5ad0766209c173913c8eb70f0439cc40508021d7ca2785c126511aee348940519f519f63a387b30d0e356231cc55b0bd918ce4a0802912dd185620e92e923ad184e2d0869110f118462d491c88c1716942d089b68c131a4492546038d2234e2300c5a70acd162e3f385ec8acf156c517453780f246bc48b95e48a2b101420081090a2912561d29246891b088c1b882bf04aa260c01e8024886f432c21b90a88457119c1db88db0c7205ec2d887a30b2e26240f5822b09d2009c0d993cf23d6109c012448b8806101443b448989a22e7222ac3d5128901e62b385650ebe144a00fc55f0b5e03cc5a2801f26a613a42738143013e01e4334846088431c244889504882f0cf419f83391761104e03091a687ff16ac3e0404dab6e01321f6cbf5025d0fae14e8490811f0e4c04743e78b3a50c4a4843df876e56d21d7c50f0a163e4a1bfc025020602740c643778766498a1b6c37923190d5e2e484d126450d267c98f9b0a163e5a195c67d27c90c6e01a805520aa01c48e040818c5a19fc013400980120202176c0090c250b9e004842080f3002403c429b801214da031c00900c50a5e004860084b3002412c427380120a5a009c009002503a600480e8844f00241134267801234ba100c009069107de004841683d7002420941d580120ffa0e4c00906fd06d6004832a8367002418d41b180120b9a0d4c0090401064e00481f6831f00240f5415f801207520a1c0090391032600481a8817b00240c74071801209ca019c009028500a600480bc804f002403840258012009a011cb5515c6065c57d401f88a216348de401989c217c2008c033019100260088019002244fc301861506da1d5c00484950aba03cc28140198c120026301801f0052009430a885900320d5c3ab82310012008c46690648047180c30a8757003e00a41f48267119a379200cc01f00520e9cade81b3036248c2008c2ed0022007c0128029127d004600f86030022008c30a815f0052229400c835d06ae064c08187570a06156c2f9401982be007c01483a7036206d412a868700021efc1bb93eb0912122c11888a50c16180c0d9801900461854109821107ea0f3c00483af2b1219dc3ba81271326115414d43af92ae24ac0cc892486ef007c0da81b125da00a218bc37d0b161f6215dc3a129721a5ca1a426782f60ecc8c541bb8db22f1a0dbd4252bc902ae2b08a2e803f0ebc00f80ab127e0f9c1f6826681570ebc055828b036e0efc49541b792be0f740af8cb70575007e1d7895f01560a2c0dd801f036e06c40af863302be05ec49f86030c2a24e43ab88cd05760d0c6fc848c857724e44b389a70ffa168439c8930803f0ebc4af80ab12ce06ec49f828b0c22180c00881b50032007c1b7837707d61aec49882b10d26057c15d8939062e24f41dd8c40862f24e449f896710aa31041ef8317119a423a1f5c1bb0766057a0ddc3af03760fc41f5826792be02ac4b386110c16180c15182a9126a1aec49886931c261efc8c58a7912d906ee1d7895f0156259c3ce86110c16180c0d98615123e0e941fc875b079e0f4c1e8893d12da24ac0dd89350d9605e480e8f552126099c1d082a91261247e1d7895f0156259c308860305521aec49886930c0618543ab88cd22610ebe15783af054a24d21d7c0ab02be24fc1de8967072e0a2c3018615125612540cd85ad123e45a449c8757134e0d0c2d0921f129621fc6ca94e1229a2544af2896c86db0ebc1b649a792ce24e446689a586862f7a055c0ab190e02ac1578494934313942a78532933b071c921499b83ba560a4cbc5b50f81264e2aa929a93231d7ca2785472ac1215e243823910ad037e2e491dc8193032406f498b89420a0a4c4c4e723b9261664d823309f6319a4c1c2a1231125fe2ce8749243a22224bec3450e9250044014979876e57322b1c3530eed04b6007800b0259113e2f3844f0ac525ce06b8184809b013477e496b8b8252922f4c5870bd111462d7845090b3009442c44cd80a21332369c5530da5256e21a8dc292870cdc687461b851e186a483c5a7295d02ce2d380b291df1c348d244198a9e106236fc3d90dbd1f461e787d091bb169c4a148db8b6a579a418c5c52a890bde1bd82f68d471a8c6844235847a08d209dc3390275099e13582668657028c19548238f3a30fa1b3c36729190c0e3cf8302895f173425740e9875e03a2113c37f044d200e1cc95668ffb0a4cabd441787ae105a3c8c62725951af619f93368633182c18c461b874235521c4c3c51cb90bde1c482f68c27173c040c3ab07a60202203c4e5059f154431b40818fc20204203416b84465592031c7df0c2500261458931001200960b580aa8013018c49881b3036a0a2c30d800906de0e9c1d9946d059d002600880230516002449a802528c100260048609927e247c0cd892a80130a2c8e381b50362) (ReplayFast.packedGroup 6 0x24ae26491b2924f241440149218fce46da48fc223053a1962488c7ef18a523f607f941891b729345b645e98bd249fa245c747069d0d8e2458363033224b227fc5530b5e13fa305c5d10c15233603e93b900ee0092458c50f214d22ae267846a914b45e4388407b89ca01ec23391bd05ce47f2052c09f014a009244ec6290c4e25e226ec4252bad007e26e801e913302543e5c5b306ed1856044816d1b7200d401245158f921f2c3ac86c50c29122e493836309161454490489588de032243ec095256d20063b086338712219c319445185ca119c26987a7009e11440a1855128cd1fe62a8929e8fb316e499747d78b720022309c3452939182e3eb87db0db21fe2293d4b9051a45aa004c5d100111456a88892d033e2502245c19d125910163af87d8880716c4004436386c62562200c0c925190d8e2938941080614544b785a706c6172c01486230fce1d642f6853b0aba24b42028179131e25d44cc85c30b4a1e742004405925a06544934401880a100424545158806182c3009511196e20043f687e70c262adc4fd899f151a29542a183450cca1d242e185152bda1e6a400c5ad288e16b44b192950b5a4d7427d8cb702f610042ed873914aa2adc3a48e1d214a1d6e24b84f28e73176c2d6935d02f61e9428985688c1716b49ae817b08060d8c55387a50b9615a43f392fd0b12144e24c84f288070d8c300875b0c16100c1d485131506544465b898f128e291c1a28739154a1d246df8a5b079e557c1a887ef1cd62a84154866512fa285a39cc7ed12c6430a289c75b0806182c3009511196e20040978543080a10043af87390a260f34453897b13ae23c41a2950a9003180440087ed12c61aac8614801950e20044fa440388060d8c30089b51376268c400c3cd0e711d6e293875b13bd1f661a287968eb70d8c2938a730b821014200860114d6150c3af8513235e18ce48b88d08c170d8c2e085c513d1180e2e48578880705dc293863308061d6c4ef84010a4e180453585430a6d100e319860302ee10043ec85430c16100c29b89e688071804319840310fa20023ecc6010c66100c3018a7f10fa2a1a201c5c102ee1e7c20284030b4a1f6243ec7ed0c7921de3328792900318cc0bb860108022a1c4fa85430a6e182a319c3630c062a3c4f48a4d06c618ca301c1770b46180c3cf8601080a100c2e087d98c1621dc2a189152bca27923adc3630a4e18045358a730a86182a355c543025d18ce2ae8195131d182e3cf84050802100c2e0875f1155180e4a983638a9e0d8a23cc425010911de2d484df0bd50d8e2e386010802293423b85ad0bda17ac260860b0af21fbc097836315322a4c3328cb72a22290c4c683450e9215343cd844110fa23ea1b1cea3012a1f9c3f783a90982101420189690f3a168423c889906c6184c45289ee86c7100c2d08479113e22744498601025e10142008d1906c6199422088cd0b8a25ba23bca4d08ee1aac2938601129a249c31988db0c0625a2355c60b0c2617c426c89608c271fbc3f38ab28c17149c4a0447788ee182c60189608c17149c23a8a7688ef171c526860b0a4e184c23b89408af316ac3f685ec88ef24b43cf8a4d0c02101420185c50af2227c4a688db08ee1a1c3488b9512d1184e0bb81791345182e2cc85ed0a4e182c3f689b10b4629ba305c60b1386168c54c45278c2625343ec86ab0a4e293429d875b0342247c29d855d12211d6e4e3875b13751f662a78a4c8d57184c4a686ab0c02013c377852707ba05ec2e48a4d0c7a119c3f986bb89e6326a355c6bb0b5a149c30986ab156631a454e46ab92561aac3d586130782157439c92730fb2137c6698a8e8fb3149c1ee87f310011aee49585270c261aec4c68995133e137c1e0929d0e72263a35dc6ab0f56149c3ec89450c261aec94e84df12991aee495854d0d751f6629383dd15661fcc3ec8801a8162a82355c80112c2149c49584df0d561fa455b83c112951aae26f85ad0a4e24ac2f785c70d562adc4ab8aa49003184c5498a990fd25392293c5270c262532293c5270a762932293c52710022932293ca4d112a22c42938347068632dc2ae898691630fbc45848f9a3b219da44ac7ab125625b433288f907de225247cd141134122564d181a112f52006495896d0cca10042ae893d19461f7c1c184c1127e1104149889311ca1c2438586c50d0e4a444004527872e0efc8a0892b12da19942d485cb112a1d2429387990eb223e4442880711fa0a4c34987050d8a1f6c1b7913d01fe24ea47eccb7140d23e61df9141011e066c503938f1301149e8a0896d0c0223f440585f5011e149c5004895872e1994200879b11e623e447e8905112a202c90d84410dfe0f924d0c9cd13ea32dc4eb88030686500a4c1cca30fbe323a4b6d4e112c1259e2d4951e92bf1fa405a49578a861d6a4a8c5c7134113fe233927f09ca05fc27f811f084a517227fc15f09fd249602785968c27184c4b084d9124a49d24a5d29d154a1ce62a18738928f150c2a6898e927316b4a3a4925927224942ae899f128b066c4fd493f9302066c4e649398aba248449c81a10336268a245c48b27ad24e649a8938927b26640cd89f49273184c4b049358fc65392492c54f0a76157448886bb83361aea458c197033625d2452c1790b8a22c235dc75b13d1184e49681790d76171430989690336)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb7c4c684c7019a226465b8af285bf471c8a089a10b36227ca5a919104460ecc0bd8769128232dcaed95a71606267c4d1876d0982130c097841d0dba572c18a8716819b1e8c64d94a90f16033416f837f03ba03147c6498f81ae53f23b6caf307ce2bd23b4c5cf0dbe1da43b681a9133a089a08dc11b0049227e65b8995134e45044d0898f133e269444f84c7131b2c040ce8ace913f45044d0859b113e326c8d48f31013a576cad383cb131a067456787310b9a246c45085d90a76570c20e80c928ba04140928ac3056a0ce44c3498d96022aec398854b1501227e8a089a10b3605ec4c695a70f4a173c44c819d15a22b3c44486911216227c27285b306ee165c04a8bc49133166c5818b0113462224348856f1216227c44c847c931b26a40ce8ad1131a2b3a4d4cb03131a2c024d3caf1033a2afa4d2c995131e38c4ad395db1282267c8a089a10b360ecc4d384c1098604bc1e589a9033a2b4427285b324f223a44d2837f26b926a658185511112465428a49a7931e38c4aed8941132a267c8a089a10b360ecc4d1819d15a213942d9927911d24d741bf8ad3134b166c4448903229a0f9c2e68ac3024a109496988d093472c0c72f8aba93432b240ce8afa933f2b044ccc19d15e52656a88898f8766062ca5a498d873a51fc39849878ec249bca48471f8e3e40941794981814600924bdd2df23d6133c40849758d661a84013496f9a7a1834100431f863e1d0c9dd49618dba25824b6c05702610c0e365821f0606240a4b4c5610c212586038829d133525662d689578b921364a2a4953867a17d24a6c671054a2334a6940ef876603ba4a5d28f1201251e05291ac90931f94424493f853e280a49dc3d90fb924b627086c2918f1e9c8f2436386c6231a2fcc3630bf123161b188c48fff0d8c3ff491d8a9a236e33287988e5350640bd8729009e172423384f3149921be23386c506c91ca62e484da8e270aa44a2470787ae1f8c6cd467da6f613a40d940af99c602bc93e933882d70a840b54453868a25fa142c67d0f6104ee3a489a4820f2bf4083828511b604ec1548285020e1c4c5bb8707283e1fb45be8b490eee114c3b0863d15ca2c4c5b680b101323c72389c285020e2bf40cc894688a7041c89f8285820e2bf409d828b16f6114c5be82850e262d5c0cf8197077e2ddc5728ca5126a450459c8b7928e22db2389c285055204ea142cb7b08a62df40838afd16260a145ab819f032e0efc5bb8ae5194a24d44378b38850b2dec08395111626114c5be810715fa04ec57281990b4a2ddc63285690fce2ce436288891216201c3948b7929c21c4c142472982760a2c34988e70e0a130433285f10ac22d8a229c10708a6471c3948b1290df1ff45bc4729820e114c57e872916ae067c5bb8ca516720f3409d828b18821a5c1f78b6c8e53114ca88810689bf1b2ca1b445395fa04ec572819716ae114c5bc84df1692521448a8905116e24b226fc45316f2041c57e8ae5032e2d5c09d835309be0fc43948b1323222c9ca848915120a460c9a0848b16711ca657e8ae5032e2d5c09d84df07e2041c2298b79116e240c8a69509231e2c9a26fcafd15ca065c5ab83cf08a62de4083813b2a1e2ce48c18903229a0a8ca848b2688a7041c57e8ae5032e2d5c0cc8b7702761fbc156949b16262b9409d872909be0a165b680b108a5041e57e8acb033606540ce8b5715ca2ddc39c8b7d050a2dec3f6886f020e2d22437c7ed0b0d1ce62d687e725fa1ce42c4428595fa2b2c1428b790b8a06745bb819b16ae06545728ea3012a04ec4378b39123a24b61548b12923b0e7409d86930e7e0a8c593486f95fa2b2c0ca886e8b0f0ea4aaf4285833a2ddc0ca8ae5033651045ab413b95fa161c142813b11b72d5c0cb894690df32dc5724587850a24b48e3893b16f60a14496858716fa04ec5ab893516f22bf41df8ca516721ff4589477b8b4217522c3cafd16f60a1449d892d194a2ce43a4813b16ae0d0c1e0877b1626161c49f477b850a471c49645878b8a05e45bd8285127624b46528b390e9204ec5ab834307820e5c5898587169252148c08915123a217c4058ceb07c9161e5898b7b050a24ec4968ca5167204ec5ab83c11296161c620869711b5161e589894b02f204ec5ab8b7b050a24ec4968ca516720d0c1e0828d164e0d541ea93b903b6161c5b6882329720acc4818329229a390a2c3c355194a16b4abc84df08ee17c42c3877b0426336c39080a510dd252e142855d127524b609d8b5715ca065c57e428582762d5c565819b15f904ee49d813b0fce0ff41ae893b027624b44a5413b850a544449d813b16f61fb468583cf16922df457e8acb020f04ac0838777287504ee142951116fa0a1457e85c5079a2b2c4a68b39073a1d244a28b4928261d8409d494d996e0a1649d8ae5050a1fb41fe8afd032a0d74565428595ca2df45bd85a50746252c1428b39074a4ebc8a3835916920de457e8c6b29090a1657e893b2306240c8a68829282254145a486c5079e4dd41a9837106e64b5c9cd8b79016e54241428b2692972b94565819515f90b9e64d82e7235124ee5bb893b129524fe61e8b78891b06a4246493b96ee24eca88893e927724ec572494b96ae067c57e4947a27e2b924a2c3cf1c0525062dc8da6927f2b2c0ce8afc927b4654a48493b83322bf2496c3a92851) (ReplayFast.packedGroup 6 0x52d406d817505da03344d38a27157a2b4410f83a10d2e49144c6828f184a242c425887d0481289e0ce8aef136e2c0c1d08697248a289c4c64a33910e04ba513c87d098e225c42694c09423243443e889681b726844d380db2b4d240610f828f1202309206dc5bd1422036c0668abd12ba2632508ca112b4d225e2cd88a1112e536a480c90b109621f44804a118b7a067406d80cd131a2bbc4aec4c70035036e4d394b501b61fac2e98a2702ea49744ae8a112351289ea5a80db0fd606740ba95a7136e2d9c3a3840915ea0cfc9f3949088131fac1d5840881b728cc0ba80cd15a2569c1e58abb0b7a52d41d48abd2972240c8a6950511a21b143ac85cd02f613942d98a2701b614cc2978d431a8e013c2948d5c9467067406695a7136e576c5818aef2a7a0f2c519493d958624f455e4a339186240c261914d14651f162de8a810f8928ce06d812e945b1a5c65a4a0387961e7cacd40918b6227e450180908cd3072433442ed8b720bb2515c2af128928a65c494b91635289e0bd85cd0b66154489e8d47009e11bc2794a258932283a3ecc6910d2a2eaa39bc7a3141e11bc2d8817b1406108c21280330fb119a6334873681b7135c06d4a138b72284a511cb0f15b1288657680991635287e2d8947c92f7131c5674637829e18da2c2c58512f5261e1e3898680f7154403d431b86364aaa4f5c3b313d503ee35480fa892b0f3c24a49898f4e2622055c5ad01550fae11183ea943b0a7cae442e38b9a0b8a50dc5cd2b09059e14f8166846b1e7411a48238686208a0dac251036909be19f826e94330ed435687c0845f0ef41e083bf182d0246048822e942f0334588493d927a52e23ecc0c90fb128562dc83b7142746a46a38a11811a27e24cac0991619149e1cb8526894b16f4252447198ae1a4462c422d95a22b4c55e95b115910736238822c822326549af403d839a00fc01e8110932b00d44ca4a0f82f655ca0eac22303a91236000848d29fd28363b08b1e94172bcc5f68b02941319342974a079752444a502c3cf1c99280e3d4939694030aa41d394f08ff32e14581950917111f4e44e86768e4713943fc45598fa61c8a08dc11b0ab127fe338802685eb18b417a49e78c8e106a45cc3cf118d0b0611188b91912077c4f381b283ab078c160802d071902861118c89044622e40ee81d5202e028214bc29f1f1a078c14b448d8d0e53a2160c2c103ca12324fec121080d27ee0af817293f31e8c2d8927e93ef1e9470049f58c4e512a4f9c5cf1ca127c62ff919893df36c48c249eba4f22602112c4e5013627ac0424093844a024a4f5c05700b6517227fc5cd09fd1c7e0e1871e939b08644e6821093d3071c10a49e7a02e009a4f2c5fb26ed20de0be883693c74fe412b46d78cfe1b5a4f0c59d0b362f324efc59323ae013a31bc0251302024a23cc63708f2575a2acc5590c6d277621f8ebc8da716c436949db8afa33f24ecc1c90846272a30bc6172b85275e272852f00ca47a24eac64d0a69274e0e1924293a31dc419649cf8b9e1b7a4e6c62b0ced272e23384d3096927262d8846d08de00cc0af8500938f12a428e49c5872e0e5457549a382fa4c82050c9a3014200923c2c7a504461e124e1d2cf158927061a3926c937f131c5aa49bb80ba472a4dcc3b32279085e8da8216882f26e420b89ba824704940918024937b070c155914493770d1c1a18bae9373105c5d9834518dd26de2a58aba936b26041bb49b38afa4e924d8c4e52bad268e4d18024935f088c14e82529357072425c49a9a15a34cc84d49a5a10e3e740a28eb8886f10dc76549a3829e4d220c3c223053a061a4cac0370221263e4ba8978830f0ecc0c3411b823e046a4c0c09d130124be36e954a8f170afc3c5489980b6551a06dc5510a2903362e980cd0be6233c06d825f87a646ea06dc5d3019a233c1d385f3231e033406d81990ba617cc467889915d624bc56d835904bd24be06d8199019a22645758aed079a16fc2e988cf0be613dc154835d29962b7457494910ec20ad419c891710ce0c240e7892f19e6197c332821901062b82497c74709ca154c2d884fc9133036c0cc80cd15da174c467889915b60aa42e988cf0be60d6403483a726ea451c56e837906f6524448a89050386331c62e91449133036c0cc80cd15b22bb403485d30be6233c44c8ae92862542244cc3a7055a4dd43b6c3e715b9036e2e980cd119e17cc1ae85d3019a233c06d83d32371036e2e980cd119e17cc1d3918f0ba603342f988cf06ba174c06688cf0be62b543b68b0301b62bcc12fc2a92292516c1bc837b2111036e582889916022bc4398891710ce1b2c1e595db02ee0e6c27b82a915ea1d848c082b506720c2c1848105039e097c06d889fa2de40a23b6cb050ba6233c2f98ad5074e0aa43b64899874e38c41568b050eda0b7c581476da6ea2bd4a488915120a1db43b4d34106b2451c3a39458862b1b143ac892e85bf1faca2d40cd82f60ecc8a0889f0446471ca5a83d128c2464419989a105be067418a8769019a2b423b4c59b296a05ec2e987ab0fe21e942d98cb7071a4d744cf82b3131d0c5616f819d238e45044d0859b113e52d48c883d104460ecc0bd8769128232dcad38ad1133e0f9c4448ac31206231c8a695050d8a1c5c18a81e503523de216fd1c72282268444f94b523220f4411183b302f6)) (q (ReplayFast.packedGroup 6 0x234444387590516254420c80010a51183e23a8acf15a600a43ec44759592102c94e940b0fda5064751803b0e7216b42b8804f141e126c8f8849908fe2b3c3078ad28817102c5648acf08ea21dc4748ad1020e2aec55c87bd2bc923a623a887715a2041c65b85a115762b0445fc749073a06da43bc8770fb3169c5698ad10ad20f4c2e586230fce1a4436285ed0eb214ec2ad87d9025e0e9c33284c507f2239419995a890ef1ce456947d98d7e02c44748f188c1f2aec45f8ad088eb2b2423a87ed00522b4c56780b517861d1c05982a91a160f3c50844758ad62f0c3a68b950fda325405888e90102346c2e48bc30f4613c42bc44638b561fb42f74449883a49dc4c940bd959a02f422484751776118c5e0860f020e50fc5df85a1241e2e641e6944f122a24144448cb71761183e083846317822eec5d08c87177e2e64297c3cd08bd118e3f194e5241d117e307944e889302f45668ac9241e16b426c8c8728ea4bfc568853b0b422b4c94e8cb7020e1d7c2fb8ac085cf1a5ca5c8cff121508ce1de813a817b2b3405e87d8824b155422b40bd958a2b2455d83bf017a2b3c568920f072e33ec2e48903229a16b40928ad30fe6513c50e85ec824b2b3c348920f104e0e5c67d890b100e0ecc0518601025e131444386c5051623ec93c81b31a7d02f62e48acf017a2b4c90783b30b5a049434391b107fe1d1c11984d50bce04bc3328319020e0b9c2248737044a37dc49e44498e6e0894ae742e78b9222744cf919f26b2108c297853505ce52c218cd5e50ebe150c48b880510ed08ce90785ad076644f427d9202824b2b3c05e8ad3241e209c11984d5025e0c640838cb713d6153c46e84e509ba1d1c0928a1086331994af2875f0a86245c48c8805100e1e641f188868467172456780bd15a617143d1920f0b5a0ecc89e88270146027404a817b240614ec361897f08be2afc111929d020e08cc93c84fb08920c644bc8cbf136e25d2119c1072bca13cc48a8463184102f690783b3159e018c47d87df25721a1c119874718ce14ec05e8ac31946135451e812e898b13143328702947b1994443833d27fe23923ecca3d159e2b245628abb14161eac3ec920f077e310445e4a438d9601d251ecac9159a28f45688acf158a290c50583c1241e46a42d683b71a8e02343d18abd0d2a291426a812f110e23848a6944f148f283c0834a45a41e05ec2d687a323520edc6a3808d0b92326c27992029487483c1db8abf00c62b4a520c4fb12f128fe2ad812e947b2b249078ad1235228f404a8abb158a17145678abd0d2a0e4c39f4a3da41e261456949bda1060dec4de4a138ec20ce450982b5288528ee20984ba947314ec6e54a3786a2539a280c5a70a0128762a78106942b0dcc1148d4694270e6c8c04a1195762b045638ac30b8a1994646456b8fda17242b54a0b85262af24fbc4d50aaa386a4dbc3d5118d1f061da86b30c521f024cfc3b50cee4efc35983fe92ff1314563478b84460f543c5495bab9e37dc6fa493d92b63b4247dcabf05222b12474cab901322af245fc5c5157e544c1ce88bd996e2b022f4c7a513e61dc42f442f593c60e0417a484d87d6061c0d9451589aa1452424c8e9019251ac01247bda32a1822352d4ab1175007600e89a08a83465461242ed8a820bb234cc2a929ad19a695f826c8677042c3b286e080670eac2d895150f7a1a9434c874d0cd200ca186c33b0619114e1488b8488130d34915436984aa51e43e0401da96a114c00e84090fae038400e81070b7615040ce924506d1185e085810915e9100e2e8840288a732dc204c19d2b550da62cd898d133e2c0c26394392a5d09061a28b32803b069c00e8240852f32dc5994241833a2bda00ed5a702ea0da40708107033a150414b80e1020e067400e91a90b720ea46a3808b012a1e8c2a0817b16022bbc2638695112e246c47d884d10362bd424a8241133d00768d4801d27c6326c07081070fd62d9c27d87eb0a8204a42048fbb02162bd214bc7a301c2041c4a094a919360ea42de859b1602131c2ec88bd229a206c3988af515e20f3c1118297106e06ca1b4c0e1020e06742a085bd16060da4a9e8aef1206230c8a684c710362c0457a8453133e4ebc153917f134d114e157845286d3166c0ce8b030a8216f41b485d9098e2c041568453196e267a229c54112862bd41e78e6b06661d7c4bf4369917a453440d8af5117e241445e914d141645fc50e8af084830e643af944f11820d1497c83690df20902176c75f08a508b640d917f182103864d080db81b6038455d40db8ba608b406d94b505da17ca06dc0db045a21242e986f7045a03842e980cd24ba05d41d484e50b664adc6a3808d13ed08b6a5a822d01c2174c1d580cd24ba284c0ba422d909203840668abd12f62b3cad38ad1045a3094481914d11a21d6429d86169093038406d80cd296a05d415384cb146e2b44ad389451279038606680db01c2173c0ce94b502ea2bbc42482ed2bc626dc580953d098e2842070c0e1131a06740668aef098e05d40bd95db136e230c50a8b0281c305d406680db033a52d426595db136e2bbc58183a9118613042618af90dba038420e92771a850dfe56a809915dd075641b837e80a301440ea41e383c6032251bc5cf109128761a58a1c946b131c46140db81b62682513c749292521f6a00888881b7) (q (ReplayFast.packedGroup 6 0x2ccc1cc8bb92af216dc0bd8993130e062c172836f06e6041c4ba897b27722d7c40d8b4292eb25d405249938d8a1bac03a8b5e9313257457b4987aaf216dc9aa92630186038c1b78373004a25d60d98d6c92e732b43ee495d833e2c0400d8af317721a6c5818c251216212c655809519e11a6e89f8bb88b5f154c8c3406b8db217444e580610b5e25ec26991b7261e06cc32b8429240a52b42af8ce30d3601aa4a5c02501cf0464073476d8cce4f043b6493bab522392461c4e50aa627244fc480995da2ba456b8ae312ba2b623fdca2116e91db619c87650d3d1d0600d8ada8a7b14f44ef46b5a5ea2fb2166c21f02ee0b322ccc339056a261a2c9c3552a3913fe3b68aea80371a1400d859922d201a21f6c4c315f5006e65b801b1771069657681a516bd006e00d868484eb1d843cc401b996e09d457783ed058e13fc9628b010ca2006c2dd898889ff09d41f684ff2bb60d641d282af29e2451c1bc8af5160a504c48a80f9120a24ec17844ff84ea0b1c1f68651003614fcaed8b0112ea2bba1f6ccb707da09d4581923504ea2c041ac8c7d2bb6216c1598ad5160a19440bb839f058a1ad21f6caef04eb06640ce819f1326164c65b89930ff6252c2e982750e8206640cf8bf90b7e0b1c404801b0a1214fcaad84ff27aa0fb44614741833e06645fc8bf7184a243445085bf12e61764aad874093271a143fd894b196e4b140cc8ae915d62b5c32885bf058e006c4c4c53f12eb556c4ef812e8ff732dc5dc8cb70d0a0e944a58199058e0d6432886b500360f240bc8aed15d62b5c3cf944f0742087c48a87fb036e0acca31494b996e252c4ba8bb892f705f427480f092eb31f41ac8684929732dc5dc8685129632640cc85bf15da14fcaf2891b1142176491a8ae912e71324aad812e92971b4c08344078b2a101a238c47118a924ee3a393412bc22f42404c5d312761bda0e0c0470382074a3dac43121c51d3e89690f50a223f02336c66d0ce6009a2a0c97b159112f67a684bd0dea1be488744bda2321bf488844758eb253e2239d0c10a223e8a234c1132b590aee2ff85fb0ef9090e1d28a0481e31e942e884bc81b707fc9c0401b820e553c4c984750036090c1d2847301b60d649628199019a0aec078951101f21ed45758ad718ee2b72078c3c902f22bb458d80f1194e087c04a874e857711cc06d83592995090e23980db258a0d642cd83a51326033491a854116062c143ce83cb15aa05dc1d18aef2a7a087c04c82431219006e00d8199079211cc06d80cd057654445748ad712ea2bb215dc0cd079205e423980db06b20e941e98c7d228e0a2c2a0846915ae2bac481821f0f3a0e8443882bb056606e46be4243901225cc121401b88e6036c1ac80cd0a822c0400d8c7d16062b54304890b15de212c44a401b9602131caed8aef00362c12121c24329711d3e5c48a290f3a090e1d0869704851506239951101b511d6aa789930e9e1a140cc84750716544457144758332252c2a08ae3193211d22a0d38f033203343698540929706641ac8c7d134e11d65b88b7315c6285c23a87dc8a831504576474faa9e1d3c57d838b06b20e942e989a70da61fc479983f88e9f1d3c0ba47dd843e0a3c4a58c248e9f267c07042439206242c438884b0566360c12147418a922fc236ac0951a0913fe36c87dd0e9e174418b89cb0faa0f5c4c487408717173436a838b09fd28462ce859f17b5283e34983a11485269e3d284fe9327269c35a8c0f033e066462d951117c91ad64d389930d6927ee26184a493bf167461284c92871264ea8889dc8d6b269c4c9819f034a1ad45e94993982606644c949dd95e2066456c49b7950257924cfc17b05c91a661d38698932732dc5f349798c0e5052455c467115517e642185f88e3f02d407c83ad06b625e438f451782161d9428b4975851e25d24bfc76516a125e63a98dc1049235da2c9ccb7171d15065748aeb15ae1504398446995d22bac6128ad6880f164c23442e585ca013c03dc4cf00f6101a36ac4d305ca1b544ef47c58a7e1d7c3e249758b7a1b2c34a8c4a8dab1b542338989028611aa16dc53f020d086e16d82dd0372035c10d8a3902e521de2a989fa859b16943ce8399013221dca5c8903121a21c440482cc87870ad41e1956b271524f63a4879711e223cc4538905174d21de34b809926d652e23dac5532a7108fe3da823e846b087c349879d127a0b2411a8876927b1e74a7782cb270a08fa476c8eb1d7d017e02f84b891d723ac4ee90ac91d710e421d8ec0918b3b6476b84331d991d4603281288d5b002c08142278d5a16c44628a190ea2089a462c5b10e9a2862113c227039257aa1b4c5b106d11d2e46288eb0e951cce1b8873281cf0afc073939891d323b43a5489f913e40b246dc1790b8a460244ac39f2a1921de14793dc8d6350cc48c469f8a86236a0d8c69f0d6206c201ec3b70b72531c01e47d9912a13ca1b4c85f0ff608741b447bd8ebe508c8bf46c98eb2512233dc3c12ac50cd615a83352915183e1b388708beb0cd4aa64475812a329a1b4c3b506d1108e1a1808e81eb0d0c2fa40e581ca03d4012440b8846154c99d422188ca1b2434482210cf502f6566840b0179112626a84488817102ca6f8ac9081611d4567860f0b4e502c94e85710fda04bc0278ad10d22169c55d8ab90c12240c485914d100e) (ReplayFast.packedGroup 6 0x1ac569425f876a54ca0d1c1b3261e1bac1b640f7a38e00ca071ca0b159d038607080cd006501ae03594b501c6471c0358bb881c700cca5a806b81c6068c066829f074e4c3c37580f70e2e1234035878481c7038c12f801b1331097e019801b1581038e0d186e70346038c099801d033a05d42db8b03075244f42ce80d7054625143098af4823700cc55e40e38346491412f84a501c22b4408d82c101c6041a12fc1a3248a03dc019898d02ea2b441d485b7227a035c1ce8033157a30943a48909054625144308ac304be45d214ac2a306a25344a78425f86722b0a07bc3a707a6194c37587170d4603da0d1c4030346097c09986851331068e14a825f003a068c0ce914115a90a5612f859b248a0a5400e854b068a2fb43a48909100a1e6c0ce866515de2bc457c86d50fb9166e12f8541833a2c0a14ac1331319097e2a0859b019a041c12f8685248a2b448a082c10b3a16ec14a8ac08b3705d412fc25f0a8300cc9228541157e15260198ad1157a24044c64541806605d21b6c06b06d914f62dd85bd179d149e3d185b11435145eae991c089af0a848d044d386e2577a261c3450f7912962c180328717130c2cd854909490e061cb9482863f166c2eb41c1805e070216cc5470a2d089e155822681230e1c048406b85b201aa119c39104650b062a080bc81eb0e4407a427d82fa1e2a08dc9e101790076099801c81ef0a7416040a184fa0282057c5b328f901ae1c0831e806700cc0359511015d038e2dd8294815f17d45774033815e0664019406989ce1d5a019c0e3015e01ac00d8069006649142ce87ab0abe544410d8aed09fe22fc1a981070242020c0b8403380d6544418a80e300d201ac3f584d7055e00ca034c06b2a22488407b811b00d20e842ce80e30abe02bc2df817900d6544400d8c2512122b6c5718861100a1d2451a853f06ba020c293913b020e2b6406b92b107920a3c11a947b15b903de071811b00d21eac2af801b0106174426784671a0a22ac2308d3b11de348c8c2836501ee19f208dc0690f56038c2af80af00d6544400d85d30fe2046c35f8aed24421eac3498c25223a240c56d84ff229a0d4c46887892121046e0359511015e01a42ce80e300f6041c3a088bf15d901a6035951100d2182c18a406980d6544418a806b2a2248840359511015e038c1c58aed016216fc0348ae31012131c06185d7020e139408d80f7143d0e2e03580e3015e544400d8d05115602543438aed24420eaca8885bf15b60e6439f918f15b1038e05781990716038c057806b00360d74157859d0f56544410d83fd07da1f944818aed229a22fc27f88d10d92041a1f6c88915b50e2e035951115c2038c0359511062a01a41d587eb111649147498ae315da15244fd8adc81c704bc07187ab00d654442a484d2809b01347ea40e3825e01ac057835d0b7e5444910831500d20eac63e918f15da15244948ad8815f038c2af80af0cea020c71a40e3815e01ac9228af9003601aca888af3015e152415780e314222c0c4448903121a453445095db0bb20fb4582838b07ce041c57a917f11820f3c9ba8af10d8a0dcca6a40e380d655b4057c06b2a2217dc1cc92210d8e038c1ae808318fa0c54612890910c220140578af10fba025468295a0815f0d7463e83150e92463c15183fd29a202bc57a40e380d65444910812f06ba31f418a8693184a1d2429e89091216041c402880701c51b1e03595110bee174c1ae8b050d8e2bc41e882a313d91b1e910821f0e621b2c1e58917123246bc4298807051e09b4495812f0abe020c0b881050b322bd409081070a7e4afc4b5453d8b7614f234dc6c721a1182e201806a81c7152407145f780d6544400d821a8beb066456b45d78b7e14fc4db4593812a1f74578452786ba46dc8c782a329a202bc56e44d395aa2ba457585bf13bd0c56581819915d50b6e16d8fcb047657c216dcfe51be6412a11bd00321724b847d1421b95e6066456d40e38cca13243c983150e0502be19c82b5043501ae0718b0d177201ac66982da80d701ac0718b550d362d74a5c8909100a243434b8bb90036174c11b812f01e6062c946855f06de025444b84c1098e2ccc5ad8749015e1fd488e91232a7618b43ab40af8ba21b6430580af0eb232a211bd4b9121a1a5c261895c8377139439b95d681c7038c0cf84d30376006c57983430d362c0ca9e8527120624244878af1229a218c430880b12ea08dc57a85930eb21dc4a508b04846f0d0c2938af10e92166c1c983bb056a0f9c11985f50ffa208c5828237160215dc2e786df22421d642eb85f692eb04140908af507760f9c45d87fd160a1d644e78b0092e704848b2495d995a225a452c8a5046506ee083819f0d36134c2cd8bb901e606ec00d928d012a2c0c57982e70e9214fc1a18af11bb61752269c06b033e2bea119c3bb2bdd06ee0838bb900d6067c582913f15f60f0422f8b02836f1a4c658406b80d62c34071c19f15dd01ae5dc801b12ba038c23384d304662ccc1cc913f16ba16741c58cab020e1d240db8b5f1b7a01ac0dd423395ee038e4ae8bb90036067c579913f16061674071958104662bc2071c19f0dba0a944cd80e3014a4ee46da8af507ce2c12071d57926aa030c071802492bb2ee44ae8b5b0d362d744ba8973164125d64ae898916b61a6c5ae8c2512064534349859d0036)))) (q (q (ReplayFast.packedGroup 6 0x544400f41138ebe0f34a7b401f803605d4116822918e2089c00d8b4b15fe007c3b285c302262d942a1893c844f006c0ba8033045a08a4638801b073a00745b78b4b0e9216842d982b507761d9411387b117be2e0c481828b238e28541ec86db1b1508a60ba8749045a00cc00d801d15fe0d0c2e183bf1a2a08a45b28b830a861d7ca7b422d806605d4116801b16fe2bfc1df87fd22822c52116c01b16fe2dbc7328903229a006c3d5801d0dee30aca278b8284531b6c1ec82a503b60d5422a876b05021dbc114894d05ed069e0ed94a6813f1a94119401d803a069c6528b1d2a22027c1178285045a0e5c0d38ca5003a2d0459891c7067a2c24146867a845b0a1411781a7003a08b204fc09f050908b66528c1918f60f248e38c3508be095204fc7ab034e329400e8b33045a2cdc655855d013d0a160d38ca5003a44fc59f425587de31d2117c1a70b96329489f801d167e2ccc8e38b09045a2cdca708969167a2cd4349866519560a3404a8c73108e238c3858705098221ba116c1a7194a007459f91c7161232b41734227a4161ec20d3c01d196e03ee00d8b3a803b089c2d6801d01f6069c117855d238e51d41ee8d350caa31045c386931635089e0d380fb00362ca45c18655051a471c58a421b8a86387a0d3c1a7043624d407d8af1077a007458087fd238e2bba10dc1a7126a03ec1df81a707ba00743d5855d238e293469a869d1881069e00d801d01f630540d3801b003a03ec59491c719562c5404a92eb05ce2dba0d3c01b16522dfc14887fd02762c542d0948116dd046e3af897e81f703ec2d689570235027eabc809f06aa45644a541a589824a8a0cfc21f278d0676055812e83331fcca8c411b82365444590411baa2200741ce8b5b238e32ac69a8b0d012a087c427880281f7006ca888b58803b046c0cc817501f6007449a8b890caa0a348e38b18833305d464380fa82eb006c89f8b8081f703ec08dd13f165903ee00e913f01ee32ac5c2839101ea22044238095238e157458c94c1149a578a07bc01b17010076a88801c81c3480c5318f3e819b4fa41ed406b80360fda019c01b16b1007689f8b5c8037007400d81a7033e2aea00ec01b00660f742e991c7119d006e00e80fb0035007601980f701c200cc1d3811b055a4dd400d80cd020e00740cc818100d62c144ee822d0d6a245410d89050ed1046e019801d0f56006c0c0806b0ba6233c08d953113b9046e00d81812442006c00e806b03322c143988915120a4d043a38033019a041c2dd859f03022fb429f821b12523544097401d8036007407dc18102e90076019801d01ef160c070c01b03022ee200ec01b003a00cc0c0831513ba0b7c0358199160a060491086cb0066033408385bb0b3e14fc3e28929098e04bc12a8afa803b2d74019801b164200740c0806b034a033408385bb0b3e45fc29f891b114217642608226803b01ac00d8181034a2d6c365801b16b601ac0c081a500660334083859f0ba61fdc3e28383137d006e07b817501ee046c14280fb01c200740ce914100362bcc07082c9054e01ac0ce831f16090386070914100362b0416482a705d90c7e1f3894515e90bb61c583e7128a2b0a070c0e111790b263d583a900d6174c3f894c4850b03ec08d80f705920074142868502f611440ce806b160a0bb457942c987160db418f828502f60b24228438b80d6569a1b6c0e1063f1a1456040e186da038408382c98b3a22fc55d4285931a0a1400e819d228246b42c98aee850b263434287ab00d62afc2a480cd228214f44d0836d2a260e7456040fba96a03de08d82c901ee00cc3d580fb127e15ec10d806b09fe2bb207dc9dd01f600cc06681070b3a01ac5718aed15aa0c7c1428ae90d5e22fc4de821a850b13040358aed0066033408385bb0b3a337c264891515c222ac482855f050a1a1c1ce92190cde086a18fcad500d62bb401980cd020e16742eb40fb80660e9c06681070b3a01ac5768ad5063e4dd456e881b0226245448b891b120a46bc4158e17016e1ddc1f6853f0bae0e2c4b582bd0982131c570840d15d203ec4d5431f8796033408385bb05160ab426f9220859303dc5dc411b89ae046c1648aeb09ae046c164831f11161fac00e8ab928b600ca18fc4d702362b7c164c2c9063e2d74164c79f1936152c4a0888b09961fac00d8033007a00740708b67157e2b0455e81070e8e13ec9b683cb0732087c3de8fe91cb645fc16492708583101447888f3229a217ca5987c88237135c08d8aeb09ae046c1608175076e2b7401980cd020e2b5408985990e3e086a1dbc4f700650b0626b8adf0237046c160831faa22150456842c196ba046e2a5811b020e05ec252411baa22142416091410036046c18f819d15822b0c65f8598863f2bcc55d894315e9046e1db94ed0a1254449b682f90582450400d898d235202542dc85bd063e1324097811b033a2bcc57884c315dd046e4c684c9025e006c2de811b15822afc261c3990e7e1a1cac9431f803616f418f8af315e22aec57784c3126233d218fc19d079a175c29b95e502362afc48c821f051e1b2c4298807125619a2160c01d05822b2418f8aba8a9703dca5a44d780d62bb45af95112b4d095635b88aa83cb0d449d8405184460f5446381930542088c1ea88c709ae079402881a904a911462288106894b0b94070436d803a) (ReplayFast.packedGroup 6 0x114ca058915120a1d1c59e83150fda117c5c244538e8e10dc5c38b3d062a041c22987ed2bca2e1448a890508bf4d0422accb715d1114e3a38b3d0486114c21b877726ae2d345c381070ebe2cf418a9485122a3f14482812b2682329457444538ea62e1221bcb3d086e2d6c18a8c65159e114639c819515d110de18a8b3d07ba4824211d227194a2b3a204d40b020d101680190bd04d63cfa1fbc5f110aa17aa1f7d05f0dfe44321f6c5c10ebe151c49e43eb8b4e18e21c3c0f7116e544415241a585460c7c1518af1034a0a8c59682a300522cbc2e48bc30e8e16ac3f6838705464a542bc856b09aa04bc56c8195157e155c18c810687731fb4a0541a585460aa458381a5070e0a8c14583eb01662c8c597940b020e1a4c1dc88870c7a2c921dcc75f11c2238c472914d120a2014a2788b729721a7c1dc863d066653345f543eb8b4e15a439c85cb2b324bf436285ed0982239c29d855d0ab62e345f28be90cca25f20d2c38705460a2c3f381a487b7134495441a58d262cbc1ed81a515e10f9e2a3840487b722dc4018ad9196e2c720d2c9031216453440395052bca1b140838449253a069459143b78bf64cfa1c3c2af05462caa0dbc5a9295905f6238817d0d2a06da0beca2d195d043634e8b9505da0ab434a8314800f05f419b82a303660004343817b0016001c01694e909a217ca06cc66501b100b6003802d070e0dd4000868702190cde1ba918e806700cc0cd82a081571184055417582ea03dc07d82df07520edc18f8329231e531415087e1066d0ede0ba80f701f60edc156821f07320b7c19488db0fae09ca1dbc17501ee03ec19482df238e3cc41508337866e09ca16ec2b5120621c410f918f063d05d60ba9511054105d607d832905be16cc16e83b707a61f940ba43b784e603ec19482df066f0db431942dd862a0ca407d833702660e7415a874929ba035c16e947b10c2168448482ed1006197415641759aca1d2419b839d056a0b740ba885d020e218c2e78b6107110e5ea0087ac8717256c0974383886e04ba05ec0550112057c8e0401b803602f21b6c01b0da10d0600d88a28653006c5a5431f80362ca218ac01b16fd0bde00d8c0485db006c5b742e78036325a16fc01b15fd0b2600d8c82855b006c58a42a580362b9a150c01b15990a2600d8cb284e7006c5c1424d80362d920f5c5290831071eaa584a707d504a6150825680a30144aa5829d125e0a341d983a7044645ec1f581290c9227d41448257038a081433b81db06e24a0c13984a7038e06cc9dc81ea838f2164090844a8253552c1f584a700a2552c14e892f051a0ecc1d3822322f604a40e3844b253a07ae08386eb03d5071e67394d28253006c09481c500a2552c14e892f051a0e9c1f581c7017a4ee40d941c7885612c409986eb018a02143f9843682530144aa5829d125e0a341d983a703b6084c1aa86eb08961fcc5de4051853a0fac044824d02f60ecc09482a5133a0142094d55d07aa09341d9822302f6471c1f5829d038e25143f982ad00ba04a415f8e2507190ab614e824d128a071c08391c703b60f5420481eb803602f40f58b33045b066c57941eb83d6066c1a08b0515f62c0c2a387490ebe1dea0f5caf716be2d741168b54838f09340c383eb0112048c14e82ad038e23fc42441c7849a0f541d9822302f6231caa581c703d50ab612683b307aa088c0bd88c72a960a244ce81ea84b3172ca22424d80360facaa58259074e0eb4126829d03b60a9c10a8211125e0ab41aa80bd0666197c0d08aeb15b61d241648ae90d222b8a164c01b017a0a9c1c787af121220143cd853b0a9a151c08386eb094e386c3f985f117f90ab637580330fe617242539444854f0224a92425987d6022414e822304b256fc152c6870d5200040284259853a552c1f581db04460224345953720aa549412c81c505434ccc3138214851b088caab91888513189c99942858f4e1ea4013425580b610a2117c4ab0a3908b62d088be845305dc5094227a75611aa055c0ab025d079e815878920c5068e0ce8a071752422c3c4912a833b1d1c46a8ba9222a1e3c84641998d2a308a0c5c01d19a6041a055c8ed11d642e421e90aa80bf46d402f81e6814b114c596401f8722229200eccb72a22007c1f780a5003e007405583010316066489f819d183e0f0460e8c0908be306a0cec3bf167e2d0459b845f161106660c5801d003e02ac18080a518ea30d463d819918f2117c1e68c188333007c64380aa8317007400f8961015502e615086dd133502ae05280ab238e44fc59980b9167e2cdc59e8b09166a3994149914f110d02ae055801e8033158400c40a5aa2202920bac2b50672300433340f386721c6a052c01f12b2007c05281750f561fcc2d680f30aba03be9b985ec814b029400f913f0b9615748e3817501de062c57a8aef16020eec3fe418b8e920efc0c5866710ca24144b3869d2419062e3a48343169a30f458540ef82ea02948e38af716862d6c58680ef0ccd05d689f80a502ea471c58183bf169e2e1458c86672956108a0bac01f227e02946458c9f18521db40ce40ef924e2192052c01f014a16b489f8198814b007c077801d07aa14249dc81db06aa1dac0c5837106e60ca491d80f30aba32ac0b980a52556162498e828881df007c00e850902f60ecc03880ef0f0a005c0d1401f81f6)) (q (ReplayFast.packedGroup 6 0x1bbc035863101f6544415083450b66031c1d4817b04ba07944c88107148e0b9434142c1868a151c3af85c105810b3626c84b88597200c3a488f48593119c26885c90dd64c3c1ab84bb018a2042152c4e51cad0a562ae801a849b113400d423f8c7a006a11ac55d224908a61bf8afa8283050400d42279e3e3e4c7cc83411f2908762e181090a8e0d1449e421b832e2baa0d3c19b03422b520cfc42f111905d60b0812a823b0f540d340c782ea00ce16f82a5119e17cc08e8329078a031c07b80330756067c3f0827306da234448b886704360c7c0d283d1228e0fd407d833307360ad446d871b06120c2c10e8107039e041413f8337095d086e16f88cf018e03dc15285f3023a00cc0cf87e104e60db4468891710ce171437783ab06520f1412e86cb06ba086c1fa837906f6089c156908901f60ce4114889e844f1b2c12e86ef02ee0e7c10f828f058a0b2417d889e843717cc467811d018e00cc19480f7054a067c3f0827306ba0b7c1b688d1122a17140bb82a9055a0e7c50182e70589067e37783ab06520b7c0bb819f04ba0d74a2d83fd18fa0ab4145827306da0e7c10f85c50d960b1416482fb2131067e18f81a52839031e08e83290be6233c15280c7074616943ce817706ba516c1fe82ad05160694157821f033a22dc17a890304e65034acc80fa818f0a941d185a5023a0ca42f988cf05be031c3f28273280e521407d8915074a0d6448287b10e8e03e41788379055e451a063c5f3119e0d7446787ab0fe20f4c0ce82a507461e7416f811d06520f142f98177033e0fd40d2821b01f6420c15688b7043e240c485887110960acc063861a84370f4c1d1879d06520f140bb918305ba46ec156419f833a1eac3ce83a7074a0fc415680fb070e1a4c15a83390e922424487887b10c233aca4b411d8be6233c16f82a506a60f3c08e825d034a4ebc1fe83f501f60dc41d580f7044e0a544f6411d919e0f3c2f9835305be0a94174811d033a067c07b821b06e20e9407d94c9044f0f3c1a987e5230609cc4818c93229a041c468812127e1086e46785f3054a0b7c174811d033a0abc9ba419f87564ad208ec31f055a087c1cf83c9079e0d4c0bb86ef051e08fc07d819f01ee0eac63e83f904e617141628cdf0d96455c1598915122e246405b8847100a214c44a826d06ce0bb40e78759080e5264193811d02421614083821b049a0c64165869e843716d42af84cf044d067e147821f073e0f240bb879d0b4a283c45b82cd046a1d240cf827312062424176809510e220141598c9d020e086c682824c847f0e9417b80f7091608fa17bc2b906a6216a11fc2b9074a0a3c10f839f0b4a1a4c11f80c78372031a174c8cf09ee17ca0f2c1a5063e197c0f242e79bae03ea164c3cb0d621f32144c571009d00663f78018806703dc019819d051255b4150428980660a8489f88ce80670b7c099819d00660b2407b85f302ea0ba4a65403382660a2401942c9826600ca144c19d0fca1fac14482e70ec2065431982f7196e0b2221fc5a1293910f610f860e88770eac71f442f887e10f421d842f1d9d0fbe86883ef0dea1bcc82344df8bfe205a26bc97925ed132e0ca801a8993190498f44c7826a3da2261c149027a3d62255ce8b026a3a62252c4d5009d11c62d3927e88c319ac4ff445f89b249dc94b43038d4e27640a142f58d260c0c3d94253875a095c17a825288ab0d346a0442f887a10bc770443d887e10ec21c842d1da110ee21e843b0f6910fe4628ed7087e10d486f442388462f5c0d08c2288a715f49ce4451a02240642888f84875f0ebc83d44378a1614347df43c38b561f02010c3c3004226a2211c19b032a2fca1e1c9a91d8210c484f43159366515a177cb5324a506765808123159e0bbc2118315033a2e142d38452833b114421b810702462b3c18a82ef283e0eac9ab8455162e0674a628b2a833b0bbc18a8029170e1e7c0918acf283e2d343b3819d02f20ce41e1445585de048c567845128b5114e2d28451086e041c0918acf062a067445f8b870b96545a228c437020e0bbc0ce83150fce1fb45c38c93170910de0918acf062a0bbc0ce85c703d2155c5c284370bda1f9c5c3941123062d344818121229a509c46844378b4e0c52211d51115d10d3e2e5858a85df048c567818b244d048e1a78315024611445c341238246041c084819d05de2e141f6c34507d9048e0ce831503362d6c0918b4d032a2ba439c8801170d048e18a819b16b6108c5c385c705de04cc0ca8ae902f616b4a0c8ea30076139421b85eb01d6114c3ac89510832275c091889913d6251c046869d0d7e165c727815719c1114e0ce82ef170a0c54468891512ce2414ab48b70886f153c18a44238fce47ea177c2ef069f066c5ad42ef85de041c2a3831500521fb4099834f032a2d343bb812b15d2258c234434f87560c543f6955e85df0ee418a41e98b8e155c2bc40b58fda02d20cecb3d062a06741ee819b0845067659e8455033a114c18a8b3d032a196c567419d85de2d6c22981e9122a241421b831517862e1459e8777196e2ba40ca9341159e0d6407c855d1aee0674103817285df2d6c2298b3d074a0d3c23041e9886e2e1c59e83a5290a23445a6875905720d2c9d787d103d20bba229cb5b086e2e1c59e845308be23443ac8761169a0c440908461959e065422a445f862a) (q (ReplayFast.packedGroup 6 0x98c32086ce822f014c4f34011837e07e4107824d0c56189c7ea8543002242bc243882d22ba485c75e90012136011c96382f90b32142469e87652169004613981170c5609347ea820f0c524a9475e90b31eda00447d042738c56093410785431faa06fc0fc86270ce605a485590af1d7a4004243882d106a4574409952b216212c479e87a127da191485a930b04e505a68558ebd078a426a08bc009022e18ac1268fd5037e083c2a186730c4e42bc243882d22ba013c0fc8e071d7a400484d952b017642c479e85c9095a13ca08bc4f90c4e52b433981690a3e4a94027801b022e16c228fc51f2685045e126820f022e335a2d8c16900364a94126820f037e189c33881370b62067437a90b089531bd442b41bf841609340df9030826f12a42794011826e004211ec23d1cf5138e4cb84e2837f00240df820b0bce40ea0dfc62b041619cc0df90328b7312a42cb45b783362d722dac19716b916ce2f289248b633ecc09e8eda8b570f2c3a4887c8b3b1f7c3dd424d8ce209340ce43ef879a2642126c67307f613043138629001216ac1268433020e169c97e86270ce217f42fd85ff16ea1dcc3af90d1021a0e9c154899d0dda0fba219c8dd001109361fd80090982167400485c9086609322d5c4c10c4e4aa22cfc8dd020d16760db8b548b3742841cd8ec28b33106c32390008b2705ec3ec44239f6a04f476f419988461a5456b81a1032a06622c5c75309f916268348eaf012e41b22c2d0a907363b2a2a0c541216515ee2ab89728adb42f485183c51d8915ae3af944f28421e4a2afc55f0ad60ec44aa8ee28ad73b4c17590e48abf3b9c88783c521dd1546761854da1760bac862419998160664613454b9d8642ec1e290a08a932e9485d45458b924cc425c871d0bdd150e9f98ebc8a8342941cd8ec68a7f0d34179453d867a1d845fd4537872a0e4c56b451ba18642dc5d28eca86970d2c1d282b92b660abc8cf81f50fa114667d1813f20d51456544930b0fa113feacb86ab0f3113de1f6813505811366355959720910b7e004801b09b218f2030c06105bd13663f38ad31576006c3f68ad1020e1364af28915120a492c34383da89b30b9c55c41b18fbe13442d48819036252b2267c8fb0339132600d9141241d10262049034898b0dbc97240e381c62b121eac3d5044648f2261cf3f1e760ec47a044bb8076293482a44af9e1612ae78483b11e0d127688195c50a01122e00e810688e717249499259247111763a1877288b743041d890c8837f06fc107841f9d4e0f1481741bf841e3a9c0fc8ff120762e9432683cb1f9240c4250872b1e5e19dc313841f1df6127c0df441f8c9a1cac9df90370f0240e46e683cb0d561274326872b0cee17fc9df804f0afe107c00d835d06aa1de429588dd1265107e02782e5020d06fe20f880f101a476c8ae81bf06f64162226c55b001111061a887f6887b1574004443989b2002221bc5210fb510d6571818b003610ce0cd8afa875f19843b1879886930d241d790790a2242121d7c50d075d10c6a0d8ad6885f10a4010412589aa1074092442d80b612e21fcc69514650e2e22e838a87430e8c1d08ad683af075c420888f07f110ae2e4800881df1fb42d580ee882b111c9cf4411ab2e06721c0c5a10701103e4a790b2881340cc1d8902e880f11cc84e43f9885649321f8c42b082904be220812e8797153409743c98a8a04ba1e2c435025d0ec6219812e873710c40974399885a04ba1c3c411025d0dfe207812e85eb10e409740a1853a0282174c2f505d10c5626184aa8607155c18a410d8d0e043203fc5cd060500b603f802c853316c414c437b809613221b6c95f00110d9e0f283b08683155428a40a187b20282133c28504cd0cde09a814b1f290ca600b86ac863f450400d4319967a110c622430b9686065c56e430995da065c5af42fb95ee1eac37788cf160a0f043f9863d00463994481914d289e102217bd503025d06260c4850d0a163e4217ac4371f6e144488a42f19f160624287904285db088c1d383d107190ba67d790e30a1e43ca091c133020e0b9c08487670a120be409587390eee206c7e289170fde20140918547067e247451f8fb885cf1ca400d42e58906477a0a2cf9920fe051475b42df8c9a08bc21442ddaa022b6a120c34704810b160bd81a7834e0ab657b819515bd0a860b988cb0035033e06780d3028305b40a042998e9a3432139c1451f4103de07b812e84db3b740a48f7683cb16ac00440938b1a13b404980248287016c24b84710851044e08d810681f71a9c0a182852ae903de8348eaf0862419a035c9c1138500ce1e0806a8043116c010812e8013002465b8032818f146c2b6851881231d1c035c5c10ebe151ca7b4009801200cc0c58298801300cc06380091456067201ec5c30225002601982df02f2031c1e780fb2a2216cc150803d0012174407b879d073a01ac15688030d26240c485835110a2201c0488107043a1d6498787db063e1b141e4828f0879024601985b302f60b944f985e905da1b142a884c5025d00f6063803d00d71c4c019403d80660b7c13983cd0b8a1bbc03587f10c6203eca8882a1068a05e406383cf05f20ea40bd82ad007a0e640f2831f0d965424147821f058a245c48c82b3235e2014429838d04da024408381090a8e1d7c4b5891d257d079601982df079a) (ReplayFast.packedGroup 6 0x4392097c5d10942127c24b934b00b60a1cad18d350a5604bc3ed42739fc243a41f1823905a60c6437a90e70f9e1e0c87541e787c60c620e5d06b0d56167a036c009008a13442f28673009e000c2fd806d1d5e41ac0ab83c5003637ac833819902e101b6004804509a2179400887e70ce6013c00186270bf601b4709854b093e06640b8801b00d609044f982ee833314a4aea406d8012011426880110fce18a4313859d000619c4036819d0332471c0e0c0230d222bac2da8b028333006c03582410572072a036c59d09a21a72022c62905ae0022008c44f0c4e093400890af008a18a42e486270022384c33980030c56179c268806d28323a8c1d4803b03ce47c49f185b3033253c41394199841a152c27291a680db179c02286270022384c339804f000618ac314806d090a09ca036c5e7008a004400186270c5201b41e7827280db1344022862917860044001824d0c56189c338865f00da079c1fa828b034a067438588e111c6453448287f90742492c67d8ae280db179c3148627002219cc001837103320704036827393e21a6a0e0c0030c4e18a42fd85ff0ee61a6a0ccc5030652237497791a70a9501160088003049a18ac31386290ce21fdc3f98367113a0f0c02285e709461a6a036c57b024207ec19340459faa41f488581b705a602c416e8f0e8023189c31486710ce609cc008804500da06dc0e087f3113a0f0c0cc82948383070431386730ce218a4008804500da06dc1d3810c8383189c31580030ce201b431483ff0fe607040f3c2a92859070631386290ce619c4008806d07fe01140db810d0fe501b63148627087501162f387f10fee0eac27140118c4e18a4338841b089e121c268849506ce22741ff83c30fda02c400882dd008a08340f38d351e021e3c77f404589a2004416e80b1000618a433882a1008a07d478684d105ba02c43c784df1a6a3bfa022c0b1000618ac33882110562097402286190f1e1e0c73e8ef31df23c5403681c089bf134405880c30896076c0ee859883cf08340fd844a808b02c43148f0c80230dcc1b7862b0c5219c433981e7041a07d415884df0022128402244df85a61e3c3c18fe70947237426f41e78ce218a4315800309a2128c05886730bf6079c4e684f91a6a076c0ee80c30b33057c20b44f99f920b4c81b41e78ce218a4315800309460dbc1b8867303f6252419389f1089634d47e482d303ce413a225c37306de112a251c37306de0a8410681fb094634d4225c44b0501128eac38fc8892b19c43f9844f090e1344001862b0c4e124c53a810c89270aa40864487889e18a416b44859ae21252227c6270c5219c421d441b8c4e18a4338841b08771fc421d87f68837000c126906904e6000c31586270ce2113c3f9841b09a219c4086444f89a2000c31386290ce219cc1ff86030786113c757907120d6055c1e2801b20ce1aac3c08171020e14b4839444f841a07ec81086f51a6a41bc225c4a70989106e1548a7484e719c40ce41bf809e050a0b1c16900a6235c963925705f242d469e85251f4105467ea85430a824ef4834412f86de50aa024d03b20ea3f7c765815504e6012485440bb905e124a008c011217d01b617c89f08097058c259921080873b2c1e290a880233b1c1e290a48007012c008806d094206fc0fc862b0c4e000c7938f431e5208e441f849f1e89000e025806d002206fc0fc824d0c56189c338867300063f6c803802f0086055c41c80ba8087103432f812f2176224c95288e5033a3e9c6d287028007012c021815100da00440df81f90c5619cc2fd8003083600bc1398487026604f4416915d08964c2caea85232182400c32287a088973e047d187a1089e19142908fa8883711047eb40038096010c0368011037e07e4315815704e63f1c24f8fdd0c82000c41c4273805e234c243404b802201b425081bf03f2083c31586271d363a847618e7f0472012c49b849f1d8905461078ecb02a2004403681bf03f218ac8068fdf047220fc43c41518c4e434a05dc49f219901b600881bf041e18ac31386710ce617fc20d80bb1fa6428475d802f008e121c41a881302a204cc036415182a202ec1078ebb0bfe19cc33886270c5606fc008841b21423f4c0178487105a4574a9590a3106a204c02384f9041e3aec027806d02ae42742f3844f144a112a0a8c0bb041e3aec2ff86730ce2189c31581bf0022106c8508fd3005e121c416915d2a56428c27c835124d6429c32288f7090902ee31484f9002205442f388dd0176083c75f81bf0c4e3b0c3158e9b04723b1c2ff86730ce2106c02987811d924c7449b8ec482a306fc313820f01763b0c3158e9b0c523b1c27c85ff0ce619c4008841b033a1bd476282731d9205443c08ebe82a3083c7638ccf0c8e013c2538499094639fc3d0883b23b605442798e84817713e400886270ce60f1405d8441217502ee33983c509f217fc33886270c5606fc008841b0012179c2f28fd7005e08e441f8487105a457405d80e089f3083c76590a90c4e434c3158fdf0bfe19cc33886270c5606fc008841b005e121c416915d2a5602ec7a384a721ad106e0fc820f200e3a847e3802f090e20b441a9217102640340fc8fff041e3a841e290030092179c0ce86f5201209cc253900b1e52190c9f6841b0266142422744418bce0022139d26b0f9e1102131c6f50cf2))))) (q (q (q (ReplayFast.packedGroup 6 0x3bc40c88eec812304848f4402395f6024459b802316aa045c5718009016a2dd463284ca816b2bec2e28091166e008c5aa811715c602d45b981a5168e504c48a890526821d1c0488b3700462d5408b8ae315f600240ca801b01f2157428141a581222cdc011812516a902d60488b3700462d5405a800880470f740488b3715f60024011819b194a006a048cafb01222d540cb843481232bec00481bf00360654571873916ea02444008b4681232bec0df801b032a2b8c1d494f100122bec0df801b032a2b8c0bd85ad1d46506401d80910b8e13941e782630e260abc0ce80090e722dd45b9839d15f6171475180951622043439f81a484c71e8c5ca84631a16165c12591f081232bec00481bf00360654571873916ea0f341a2810702120fb45b98091178506fe57d80090b4e1574a88834f15c62dd40df81071926180c5b941bf8012169c2ae834f16ea54445718afb03d22dcca0881bf168d08ee7d8850f21ed00f61a287490a8e002401e8b550b422224484880504de08ec3cb403d868a1d242a3824d16be00f457b424da9c2002211dc3e70eb22d0c5af87e31031084eac480030425079e0f581e7161907ae0048029020e07ac1dc8b1883d700a40838aef0012153c2d381eb069e2c6a0f5c009281600242d387ef033a093458581bf157a15c41e581eb02f64e820f5c19d2b2e013c004929d079a171427285a70b8e16cc131823b0eb207aa11dc009253a153c2e387c9122a245c482880504761e4c588874705ca12044f742638012153c2d38a1a837f4a742a785c702420d4c91b91e902de05c402d865702be111c0bf81be849b1714a098915120a00242a7823b149a2c4211dd52f0c1208ec58440efa8160022014c1e7161a00240148b0901de319455e8739274d090e00188f881df079c586802916122c6c57795e5122a24140778abd032a08ee65b8ad681df002400e83590aba03e40b78ad702e603bc02b8b1926821d1c54a849c83cf2bbc0cb8ad70316066c55e40f387760cea014c00903ce2af400e8ad700522c642d3855d069e2c6c6498aee8053079c55e8009283e00a45858b1b01e62bba0f3c3450a8e079c004823b163200a458d803d15dd08ee1a2854703ce002411d8b1b0e72188c23a8ad684770e741a28547058253ec21841e780121d1c3a48bc31631072e5b98aeb01322c62024c057009106f60d3801a82a708ec73c40718b5a28bc03890330316006c107902102a6051c7af89491f1101c60c5801b079616b42e485eb0812016c0de80712382209a0dec5ad0b9237640bd849700b6165c40881bd25de059481141bd831655c495641b7827e3ad2039d1c100e50626001935882c7043435f90d082a328c4004412582a200240b193af024a08344fb41258012058c092815182c6002412187ed275e0abc1a581890d7e1a740a8851503e6154429185210621062615493ae82a3054400441638012090c3f693af055e04bc1a581390552054635f869d002300442f3804482732d4c28a412f8c020022096c5670011048e2e285ad067e1d8409194130ae2245c1e595972b51045e47e80088177062417840618b3642ba024c5a7010a04b42a78224808b4314850894f215d004685d90c507624282001c0110092011433880030c4e434c00484d109260ff2024c0110c4e434c008804500c2002433986290c56000c05d81170c32436481d8fdf05a608e40de812f105a1bd48ae90d70092129c7a34049a15240ec46e810706fe1e8480681fb009104be03080110c5243643158fdf05a640ec00186270ce2079a08bc4a1093e045c0fd8ecb20763f7c7a390d7005e09942544117a01a40ec7a390d704c6237c1bd40bb80c20114008862b0c5219cc10681f51d9643648068fdf005e4ef4416915d242e4b3486d81172152128424f930b0176435a08bc5fb0bfe4b1c9618116817719041bd93a91e450186008800320e901160048bbd002318ac1268009008a179c00887c30ce6000c3138629215e018420680bb025e05442a0882d22ba23640b1900103ea40c409c90b10f9e1e0c85a41398cf218fc366412f841a01842068009008a178c2f380110c5217441268673206204bc3e784b9096a01542c68138825f07ec10680bb00c210343138009008a179c0db80110fce000c31486710ce64c3c69a844313ea00d4908832d082e062c1538472817709340018009008a179c83440618ce6189c1268003001201142f381b700c241dc952855d00db3e5400d813d066e3acc7b2805b25dd01863398627049a013c00480450bce178c0db801100da01842ae801b02aa052c7668f75006e4caa030c5d100c2104c258837d086d01b6313824d001201142f381b700da3d24952812f1e4101b60048045002219cc3148627049a000c2f3862b215e06dc3f3859d0ce201b405d81cb02aa006c0e0c19d031607020e5d2a51d2a04be09f82948177150c0a880bb1d9901b610681fb050e01b481e900f07c64952036d2a52696016c2ab89d125e20bcc20b4045802200243f386290c4e167433980030ce2011426881cb00da0f2c00d812f0f1e32e2097c18b09a203860e0819c80db01b410690330ce619c431486270c56000c0088009008a01b40e581fb041a13442f287e7009e18640978273217e3f5c85d900305a608e41f18647037a0c6441686f522ba1e84070427384e6) (ReplayFast.packedGroup 6 0x28e05181df053a06a492181ef133a00240c9818f0bce1cd2051c4ef05861d1427d80d48143002418092d080c700ac0ef81dd053a076c0c38013238e0ecc111817b082e0d7c03180a9015e028c2c6858f071a09e431b84ed01a613bc3be80a0814700241118013053a018c057802b03b6077c0ee818701721ddc2a780090056088c1d9806303b6004c0c3829d03ba077c05780b90eee171c8e385ad01464f4c29840a38012018c01581db0eee171c1118013053a02bc8e3835f082e061c29683f7238e226405140b98012471c1af8417076616b49e980090b5a05ec05085c70a6614e42aa8085009e0a849e48588815f471c00d8659015d02a68e3802b03ba061c1d9822306f20e140ea81448143046c083406380120ecc2d6913d001202840bd83b30f0a0f642e580630f4a00ac0ee829d03b6088c41b94f313020a348f640a1801205ec1d987850b9600ac0ed80a1015253cc8f6402ba38e00ac18f40af80121fcc11f402b8012471c0ab801306be049c057802b028e502c095402ba38e055c009835f082e049c057802b0146232c0ab91c70172472a015c009238e055c009835f082e049c057802b076605ec3f985cb0f0a028c13b812b01a255048e641479dca26940ad81471d31081e24f898a824f049c8e391410036055c00981bb001204ac083835f082e179c30b8f9c824f00241d985ad227a00242ad80090b5a078c00491c702ae004c1af8417053a02bc1119141003616240c48283050226ec1ec854f024e041a0f1d295001102be00480710ab60a740c391c704464cac04280af04fd06de20b9074815f00ac0ab8013238e105c1af80b922aa41d2038c1570026471c20b8157238e061c03881b723ce015c06580af010906de0388187238e139423c40718012061c8e385ad00e22264901407182ae471c009835f0012061c8e3815700560a740388875265501c60048107238e04ac1a485c9076616b40bd861d0506122415d86e30dd21b7400d80712666099c9218499040e185c113414580120ecca3b402b82ae471c0158145037606dc8f380cb193506ee2a78008836f06ec0a2c009238e004c1af8417123e006c1d98063020e04ac093c777023500ae00491c702ae004c1af83b30b5a00ac14e821124c644f41288a40805700240a291c702ae004c1af84170766018ca1f825d036e14241c5829d042226c420c864b016e1dd4a75926907fe049c964830f0082078c7588f031e7200ac04393072a51078e1f888911086205465d8e9f1dee00aca9441b7820e04ac3bb8348828b00240a285ad036e28ba08dc11b0c2e3e6a0dbc0090ab6051600491c702ae004c1af8417123e006c1d9943f0f4616b40bd81b70fa616242e48199028a1d6c89e4145882205120dbd1c706be105c00d87a30c9a06dc2c484270012471c1d985ad02f644f405185291e9506de00489630bce16220abc22904fa2132073c0e70045048e0918157036d048e0ac80a382ae3a3a009c0090766088c0bd94191d460a7c1e89461013a028c09188b903c655247c68013095a0a2498e8331057e06ca0f1c00902463a8c04e81e328310a2600485ad02f6171c27282890b2d048e004919106660f4414f8d0b2832035c8a091c705ce1ce401182a302462e245a78801167d048e004941901ae0f4414f8d0b23220ccc8a08023054624440ce91c705ce1ce41598b3102462d02159c0092282008c2d0941901ae0f4414f8d0b23220ccc1518911033a471c1738739044616b40bd952f1206453443182b916a21d24af2944d020e0acc2b8804f05d90ae600483890eb2044c20c91d125390a8e5818af5087e2bca150c0030ced0a1e20f903284e70f3c8a5937484cb1d24a00920c81f7119c2e680fa801b245c8d780c68017003400580350801098e1759040846b1aac2b541b7836e3a5a114d14100a1055e0ab88b4837f0a749ad412193fa026a073c3fb0339026e00485570242039c2729449246e4a742d384dd092e013c295817f004a057c04d85ae834b154c4b9418185d6432a08ecba507323aea05bc003233d02662c290b6803302dc03a819d0012006404c87ef0f860024077810702261ddc3558234816f026403a819d0036065405b94df001102de00d8af5020e1f0c3bb811300121fbc085812b1f89026603a819d012328dc00440758746008c2d1869119f6240c8a6809100ea026405b811d15e2002415181db29da112c94e411d80460e8c0488cfb016e242c42588951402079a05bc0230b460e8c348807519f6240c8a68af5078e1f1a04cc8c1020d024601183a319f6240c8a68091013202dc083881b15e902de04c80910d961b1401183a319f624244028009089202dc3288af0816f2bd457995970ec21d2419c87948133024436586c500460e8c67d890b100e242440286910b460604004809915e204942248af32b2e28cc14580b50036048408e40b5868a16aa04cc107024a026400d8af30e920f9a04cc125020e008c34886ef0f860d4c5788af323221d7c3a480b10d7e08a40b184d71e2d024636586c500460e8c67d8903229a20a434886ef11a202443af81068123065400d88d10eb20f342e280090b92060401183410aae013c0488a0d016a041441880b7247e11fc0f380b10d7e02647098f190bca0b8a05ac009032a006c2ab8181004614d418184a108fe079c05886bf0132)) (q (ReplayFast.packedGroup 6 0x1de013817b009e034406a8201092e165c068814309d226d2013c1a704020a0c0938027071601dc3db8433053213f428182532962059423c407784020a0c013838b00ee1afc066814f824e0354343804f08e2126c1298596819b08041c58283024e035419586b90c5a52ec28181650901009e1008283094203340a7806522b610940a081710822035c199835b090e008c01393fd0545053e06682010506127c250814f0d7e27943f98093085227cc14e8249042e0d6c9fb8432829f03341008027050503361008283093e125c250812701aa013c041807d00ee10a45a9832f1b2e181c4f28c95037e165c16087b70f72140c38f84e902ba05940a7832d01990a0e0558169053e016c21489e503ca0a0a100c72508c5017615089e50f6e1934093844100ba13f2013c1430f6e10cc0838441024e13f4274859105321a8435980270afe064c160820100ba0e2a100c12701aa08043268427136a11041bd43ad8d5644520a1c12708822f2c64a86bf0582064c3db87b9053210cc3b98143071610a400a81071a8e0dee35581e9033a565c88a414388821afc1608c9505321edc2198773024e13f42c88503009e050c5e58441020e252420882e884a71394083844100ba094c35f82c10326112a129c44100ba0e2c18d84a709ca041c273825303260aa41d38a01051a0dec2818949080d0dee31693f70386278a129c44100ba0e2ca5880550636139408384e701aa112c0ea89e506f6140c31693f7004e070c1d684550c1a094c3ed82091b590dee1c584f506f5112e1c580550fe61edc281837ba5de0594355844a80bb13a427284410c4e467c0c48bcb0542041c4f294b10582064c203837b00ba04c40f4819d0612552c23b90d484d734d41588408840f09ac83340938d0e000404994b1024e110406a84848127024c150820709130954127cb530429081e093804f0d0e00040cc84411435024e343800101aa093c12881c5031a122424b8009040e450c04942078882041c5a982070d563cac23a44898c5e110406a832b0d720a6401344878d56041a242d3ab1cad1206a5884e509ce13d423cd31d034511de3658474880f101c23b850b0a1a3ea223bc8b11f3d11d65788ad9032e2c82238c001053a548a22fc6b926661b5a218c1a9233d0bd613c8223044905a617a8430823b05a408e845f1d7d118e1118282876f32dc0d3c1a7241d07a63af830882fb05f4238864b08e607a40ea818b06121d7c180810683d30834324835708c627940be81c10a9505f62318649041a0aa40be81e9076e152c1ab869c82fb0aa4106864b060611c4231864908560d5c1be89e5020e152c3af817c88e311c4325820d1d9111c6238864b078a429a239c42b0446051a238c64b2181118e396872f02b5117e0b4839b2139113e1488af084d741b4206844e84b70bec581417f82fe096a0afd013222209ac7a74083853e117c041807704ce09e4272841902ba057c02791e902fe195c0a1445f84ce139420c815d1361114e32684390541111ead782fd05fe3ee21ccc7010dfe443a17ac39905ea111a1ccd0ad0732427a227d06b0762419a225d0b920d61e3485f44498762432a223c4310762426a152c2790549110e13c82a1016e282221fc4e5083110ee15080b713a90a9611182a486130c2458244378e42279404182a08437086c58144358abe12f437e86f521e20f147744431a15642744a790b8801316cc004401180220022024c0490011107e2a28008882b1054004441b8976002220cd36f001106c60d88008869f0d3c004423f847e0022164c2c900110a5614a80088287050c00444138a020022200c4710011037e06f800887ff117c00441e983d200221fbc45300110fae1f5800887e30fdc00443db87b600221e1c7070011096612c8008877324b400443a38ae200221d0c73900110e36a3a8008871311dc00443859242002218dc31b00110df62bc800886f71efc0044379930600221b8c95100110d5e1ab800886831224004433b8c22002219bc98500110cc6a208008863f321c0044319a9ca0022188c907001102ce05980088607188c004430188320022179c63d00110bc6247800885df4a1c00442ed945e0022173cbc300110b96a2b800885af507c00442d399460022166d2ff00110b0ea2380088583319c00442bba912002215cd42900110ace8ce8008853f4a74004428da57a0022144c4db00110a0e901800884ff1b0c004427d8ad2002213dd1d5001109e62e3800884ef177400442698bb60022133c5570011089e2aa80088447169c00442118ac200220f7c7e90011077e3f1800883bb172c00441d58fbe00220d4c7ef0011064e3f68008831f1f9c004418789aa00220b5c4d10011056e2f8800882af17bc00441478bda00220a2c5eb0011049e2f280088247178c004411b8bc2002206ac5df001103462d68008817316a400440af949a0022054d0c91d92025c85a40a3855a483a050c4a50011018e0898162805700242ad804e8027002401583b3044605ec0ed80630602004c94287a70e860e3413d8279014209a416640a1801224e403140138012004c01581dd03b6471c1d985ad014244f400485c7239647a2050c0090a9e004e0048827001200ac03180a103b6471c095816b003607740c38013076616b44c080a301520d7c09140a98012077404284e12405) (q (ReplayFast.packedGroup 6 0x36e041835d04ce05c408f80db04f2088c272817f10ed036e2c080a105c901f6111843d05da10f4057835b087a458403e843d22c203e40b78057052a088c16180271b82036c3f9841909ca139c27480250a061d5414d81cd03ee25b206dc43d01f20e941ac916102de015c20c84e509d204c406d93ae85671d241ce84f680c7064c0d4830300c5084610882b300ca04c4065841502e50ace108806f05650aee12590ec854f1ddc20342a383760bd214cc99515bd0a5621c828284c7095c131428788b6429a141c43d08c509de21e80ae84c70b6c0f3425388720a7a128c43f136225241c5424b8892430a0a4c02702910926396871907fd0626179818906ad091e273873d0825044603381350221091612a820113c908be76580972195085e02a83408403016c0f1d1c104f5019e0338f9e838b006c0e1d075027e3eaa0dfcfa11d220e6c7cf406780ce3e8209bcccf1c1e0bac7054081826e02020dbc42b096904460888f6c836b1d4409582bf1f7906663af8aec83032bb40ca8b0482eb088c0f1414f829e41a20a0c1412061059e33f86c082cb3a841cd8ffe829f41b44a7906682931c341ff41419d4e0e6c817408181023aca09bc14902aa3d92030c13700c204dc0a0854a828705ac00d4019960a2c0c00c8ad4826f0f6c09b8439028603ac86241379d8642bc2a48143218a4a9409b8ec3215e0a542a441439d86197c2a68097215e050622090d281d303a40ce41379f4e04f47614123868255c2088cf71129e3daa081d0c9020642d44a790a682070f2c07e844121b503f622d90ea81d719341504043850e010c013810281d303f407480ea812710d404984bc8207152c37a856c81fb03a489340eba25e1be482e40e981d21bc437e906081d344a437a9056819b1924150409381260f1413140939d520ec475540739d960604861405f86be06da004c0090b2e00ac0a340438086430a02ed31911a100e61e08990804f017c01c805d004e048c220921100e63d44952852300ca4c2c4f2810701520b4c0c9809301d203340f4407380be017401392110072039c22080210c4e467c0c48bcb0542193c85a823113ca064c3db854101d640c407e883b23b601cc10281c320d2090414a40fda00242c4a958ebc81d70084105878320d1017e013843d00bd03a62918f4a819b326c4dc86be8103052c743405f80ba009c0dd84b28073009c0dd805d0e42033401384410042015c02f801b0d0e1c9c00081ef03be06a40828277009e041c4a491c1009248449468039064a03a415e853f08aa13c46a7808081d300f40d08adb15da0fb457540cd804e048c02e806503de3d446a7805f013a06a40d3409d937203ac4da403d96ba00f4599405d804e017414a4093891607a203bc093214a253c863406da06240d44a7902e80cf253c7d2405d80ba1c840138441024606a43878727026607bc033806d0042069c03b8b5301fa32dc10a830f06ee3c9203bc1bb004d01b601b92f1265610b2033c1330376069c94689b927c6353cab8842e80bb01b4013844100ba2f2c010843d00cd01b602e8027088201dc25c9313004e110402e80770972062421e802125e6039c09180930a0a00dc978806d196e004c66190ad0efe42d2049d107081e438203bc0e700ba009c13b8441227201dc31781c50d720b4c0498021233e0624150864f040a42d419684b5264a044a049c43d265501de1188027024601dc02a92f11372024c1d3843d034d024e1188077004e048c02a92f113720a9c4d7843d272101de013844101ce017413b91390042189c8cf81890542193c35c90b5096a18d474690010f6e16342a0853900e6041c416915d0eca0762039c5430c4a3f52036c0170d16069c08184fb12ed019e35f9571032646a40d3405f887a009a02ec05d13ca1ee40c98027084e09dc091804f087a069c2c9913c80bb009c13b81230882013c02e86bf03261ee435f843d034e05ec89e83df1a8e04dc99c405d804e10f4073805d0542009c13b81230882013c02f817b0f9602741d9913d04a2092c09b80670fe6122421289f301d20d7c20b806c80cf1f2c125825102461edc088898f042a2d4c03385212a7e26d202fc1a700bb064c9fa83a70542009c09184410d0e013c1548a010002017402f8b530852085410c8017048a0fa4410405f8d0e0aa4000822f138e117c23f805f13d1017601381bb04a9009e01381a903262794150828300e6017401381a90326279415093f50d7e1a1c250849f0552280423f8001236a01dc02d82150432050417083e9099901de02e80270352064c35f89e51402063c9fa877500e60dc4214407380ba009c0d4819313ca1afc343804f08c6049c0cc82a90001017601381a9032627940c793f50d7e28043ba805d0a6a101c083405d804e06a40c989e5054205a40c793f50d7e28043ba86870552000409380d50716013c02b814f0656059c35c928b0f220b8c0ba40278402009c150805d13ca0fdc0f293aa804f0804013818b00ee0e2c0b480730d7e27943f987cb0636092c8e0861d0126015c661819d2b2e14d4174810680e7080403b8169004e062c1c580d102f6013c3dc91a9193601ccab882471292005c0da819d196e286c1af81070626565c17440778402009c0c580d100ee02ac08882ba80ef080401384a1093e01dc2138cb70286004c3e595770125) (ReplayFast.packedGroup 6 0x1540ff8005079200ea002c38b01c24bbc02c89490412081c7d182371076476c1c58209040e42e407092ef00aa130c02c8439006212ac8018fd7008200140c8811480830e2c07092ef00aa2324118812280630e2c07092ef00aa130c02c8041010e20f440e883b23b6400c7eb81ab0c3e00c43ff9213021e08c4060825d04d501be033806f090e42e2037c48700ce0e2c016802908723dbc03780ad1fc24804168882d1066207c05f8fad00ae037425591c12b2e01f459e40bfa2ba0e2c97081f3202102b6033838b03fe00b2037c0671ede00a4083838b005a10e40ff81f31fae02b4801920105f20bfc17e882d01fa3e8c8ae8cbb04ba092c03784050f9e38ba056c63b070e3f5c8018e4503b101b6033838b005a002416f8209040e01b4040c15902963dba036c067005a0e2c0048209040e0b7c4a481590a31019e0168067005210f403682de80ef1cf4146406d888210f41c1820920ea052c7b9894905e60712033c029088210f40168383041207cc0d3804d805211041c1802b04d210f40bd8cb70096017c0e28733008b0634933848309e500fe220843d12c6069a016c0290812110481d4029804200a4016805700ce00fc09f814f041201b201fc021005a05a421e805500770d0400d402d82d210f401091c125de01dc0b4843d004212cc0424029805a00a4073827b01ce05a421e803b004100a601f804d008a009c014834080ef05a421e928d02220b7c0d3402982d210f40148020809b00b485686fd033900b6010802d007e05a421e801b03de06a40108107034e012c65b80670222042427d807715e61d24581403f82d210f48fb403b842e470200cc107052a00ec00c803f087205d200cc22300760064026838d0632348419882950446103400d843903de077c00592630f964cac042921106de0e3c1b995d9083e48f40338109027e00f4582959f10e5013614a801904461034215837f0076006c21c957123820aac02c805500ae12e40ab871500ce0424036804d200202fc79e404d929e3d0405f9004807f06a40de403b80321034016c439052a10ac949802980aa078a00cc40d02c606240b1840d0872000c08380190b1a139c0e481b68033058c2068439003205ec2ca802d036e1a2c3869521004500660b18439081a047414a801b003213ec124814101321c54040839b1d0a054c7624019881a088c2158163000619ac142859706fe141400c846d08c20a5400d865f087200a419880ff048203dc1af83c326fe0c840df810915ee00e458240298872150423684610e76000c14a83290d160db40a482c700460184715862103ce00a434689650e9500a6011816703ce1a5c0304019881a0a5421c82230a0a10ac0b180030cd60a142cb846f0036032401d80ad004a03b406581bf0212013400c824101ee0814014840d0291006692282e7003100ee1118505020200fc01d840d052a10e400d8163009a0524014404d88720abc105824101ed00a602682570051058e20684390041020621c86ef0e2a1c84136808100c208140fc8fd5200208e4a294153881a10e437781490296018407b867903f2141c0b2404d80c201341cd8153047208f20a9c1531f9105860ef825882bb1d24444940907cd047622c811c82630aa41784127830e0a8208fc16100c90436066835681c3057403240d5893e09a422080d481b70bcc1a0835726e21f3c48980df018a00b206ac92303ba110408d8497093e1f5418b896e819f0794176406580ca02ee0c3828280bb00241848295033a038412d8adf00ba2d72032c0bb01060cbc21e80af00ca016c8d3848b020e009c0048295033a104435580cf221e07a40ea81c081770a5406a80b701aa10f410781fb001214d40838349065a083435580bb08a20f8c2238b4281ab10f421580d528ba041a06ac43d01aa1aac85c40d5852a1042055c23b21d9019621e847280c702dc0668d2a801310f4032842b06fa02bc03180db052a00243bb81130552058a031c0db020e0a54004848b05ae01940578019023e0aa401181eb0d7e02c40868f13039614bc3fd400981b6122c1ae829507fa064c08380d500124dd41d381eb033a02bc01186bf0162043408f80ab20960a3c511400981aa0a54004819d01b60d741fe8107031e064c2458777022602bc01180630032047c8288127223e2f249c990d12a6e1a444b68469169d049e37c86f5222a10dc868411f82a21aaa06ac35d2322036c1fe80d5023e02bc031411f87a200241ae83f506e60a0406d83fd25c609cc0ae8247263903561ae919101b60ff405781db00c7063c3bb8062819f565c1d640ab8d3a3c4a032c223069d00260b7811f01b60e2c055817f031e035409380af030e125c09b8b5302fa00240b880cf26160194139813082ff047c055818702de0ff408f80ab0716562c0bec295023e0d4c20880db0ac6044c864416f82a210ac1be80db023e05bc5a98223028e0fcc0b9817101964c2c03295d50262181c2fd87d10eae068a0b7c38b023f0a540b7817f06a6047c139864f02a20a8208fc11f02a205f20bfc0af023e05fc06d816f0552018c0e6417d852a05f20e6c29502b6061c0bec17d054105fe08f816f01b651441ae8171015e0734031858302fd073614a80cd008606720bfc187042105be2318295030e02da08fc11f088a0a0a08fc64d052a0a8207cc4e50885)))) (q (q (ReplayFast.packedGroup 6 0x1d7c1a8804f005602440228093006a0cb40fa81028127003402780da808b0f3c5a98327008a0cb2048c00d06a200ac1e78009036a062406d810280f70034acb83cb088641fa033c0af0376019c5c4806d83260eacaaf4067801a10ac0ce800915a6041c2a382892b2e019c57685a5016a2d0409c93af05160d2c0364067885600340ce82892b2e450465b81e712fa2d02003c00700ce01ae0c782f2800f01ac56f8af7168609dc5628021020e001c5af876506f22d7410e829680d72bdc13b81951589001e2158289001a001c03d8b21033a2bdca848917100a2d0c057853b087a01acacb827480f71f0c033c04b004305ac14f4007885600343e180b9033a119c0b580af0122012c03d804f2b2e001c25b93fb01d614842918d371cc635e43b093de800f10ac04984670172268c21e81b3000e037c28e84eb00ce029c28b8020812710ac23380b9134605ac0bd8947018a4fea048c00d085602bc21e82f30f86028c11587f28097044c025408d887a0912045c3c70a7900ee01d83708113003407c408783760a92042c43d04010206111858a80ff06ec2934079844613f203bc2230bd101ce21e861480e306ec1284003800610c2037c43d22b501a605c80f080cf05ac902406580ca05b202fc43d02e501660dd843e80ab10f402a4049887a140a01ec2950425006600c83cd077e2d7a00ccaf707822c12006c42b001a10e414a805900322b0c01e8add01a205141668b51037632dc08382b3166100f60068019007a2d0c14a81a1158500f6215804880330a5404881a70856024418f8439052a03440a28019158a06ec65b803d020d0066215829500b2024421c80d1028a0b3402f83c10a76094c083944f122a245c48291af04fe32dc00c8079111208b4560405f95a62d7c02dc19b1609016618f8b03063e0a54568800d169e02442db400d88560034024c1a90872088c0ab400d8856016c18f8295001a006c5688389049a14ec569876100be1d241db8ac0801b10ac02d833d05f210e4129810702161d940d08223028a003421580590eee10e414a844d196e00641af907b1f364a9402480a8801b10ac21c810700b2088c0a2854715da1134a5180190019017e19e85d50aca36fa02dc439053e0a545628439020e151c085876500b6006406391af122e206c0b08b5e80b710ac1dc40598872058202bc29900450156032817080a7061c13f404d85da009a010c22706ae05ac010864908ce05ac235802100fe0a82025c04b0056185c083404b8eee00240958fa8808b195c22e404184e22d0201dc2230a520c0201bc44d087d00d61e784d307e900c6323805303ad00b611790b6804b00d4018802d004a3eac0998037026a3dca01bc03711320a8c0024031804a3eac0188035041e04fc2634035805a00940328142806300940708031003605ac0164031804a083c0e1402d804a019411f802502b63eac09a813f20ea083c016805b25e23dca016c31100090096012802d087a050c020802d08723eac01d803501d602dc32790db027a3b540188ea480770094016831504d2013c7d5865f027a00ec1c14041804a00b41348439087a013c7d582a10706050c18a813d007733bc3ad4035827a3baa016c02d1d96025c85b402d805a3b2a018c3050a2225c2016c0312212009404c80eb087a147c724802d0846006a018c0251f5608bc21e80990a3e03ac711802d027a006a016c64d01724aa4233870d01f628ea012c51b00e600b421c8031006a041c01280b7224900d621c843a806300b421c8fab0a1a10ec083402d8872114c21d8107016e02aa015c00905bd00a61118a1a804b14442858fba802f03540024015887a0b02007c4390716127c039802700c242e485e86f10339002e343819f1dc2126c0ce869d0046024c348829d02aa2cb483f81f102bd001601480050516003c21e811b04d211040158017004a00b40ed81a702f6258c1148383001602149958015098a01146a3402d801e001400b8029087234d421e84cf004a041c015844104d2046c14581a7058a1f2c1d9809d1372078427984990936248c02683830ab2012c07486810626040c3a7875f2b2e31b2012c017001e10f40d380170052003c220843d196e017a00bc00f00521104002828b07fa0d4401582690236005c14680770eee139c13e82b90a0a0dd42894017801e00a4220800505160ff41a8843d05be040c1818112801f041c355800f002e001401484391ede00c401680050716047c10383e3005210e4004848b00ca046402b801705162b7c2158183095e00d401280890116023426184911a6a11d422a8261097e2ccc16882230a06051c9b182870f0e406c0f68fd88063003c00b838b000a00a421c802d00ca25b40698418805b0b7c26480e2801f005c1c58005051604cc04083c9040e3dbc09a8fa300ae02140078c5f07923dbc1c58133026a3e8c02b91c1095e060c9468081040e080c1a6835106420a1c0cc82630a061064160862d00d1005e1c58005051600a421c80e125de252400b8059005a041c1e480311f4604240ce8617128a2bdc227829307aa2bba018c38b01c24bbc02c810712920ca401881a71512063c15340318716038401492ef000a005c02c802d020e0f2415d402d81c210e416f80e3099e006c8be8071282d0016014802d00ce0e2c03681070412081c03780e125de) (q (ReplayFast.packedGroup 6 0x66c011819d0d222c0c006800700560114011819d0d2a079c34383b51c7e1d1c00283dd000e007c00981bc803f00343b08007000a006c0cd83bb033a2bcc22786e1026a007a022c00d000e008c0ce869503ce1a1c002801b008a097c0ea805a808b00340038023033a1a4401ec005003600c60cd8b028057001c002801b10ca219c431885f110623c40d0802b033608b465b8ad4805700340038005003606740108107068e08cc37e84330e8e1c440a6879a804300341dd8007000a006c1a3819d0eca042c0108291013e00b4015886710c6220c47883e504de0e3c3a3803d006100ae00683bb033a0084148802d0eca001c002801b0216027c2a3834700461af41868361035e0adc0e8895310fe220c110880504de00ac3cc4031801a06740108291000e008c4348807025e28ca016c00d000e001400d8347033a0e040114021801a001c002801b02161d941dd8347033a008c010809f070200340108007000a006c08587650a8e0eec1a3819d005a0f9443f888310c6229c40286bd061a031c1378799056e32ec33188e8805b0034215819d000e001400d876507760d1c1b0838f07260e5435e81e710ca218c44d88f1033613fc137802d0e8e09fc2608031007b1a1c71f89c5196e2cfa018c00708f6008a010c3e1001a1d9400380050036151c1dd8347033a008c010856f0ae615d42bb846505b222a445788a7120a21b44788e6501e61af41378799075e0adc33181ad0e950086006819d000e001400d819b007a0a4c0f3810b0eca151c1a3802300421be437d879911e223cc0d088a7113600c201ec00d033a001c002801b02161d942a383bb068e008c34786890dfa1e644788863114e1af418680c7035e0adc32385f919750086006819d000e001400d819b0526079c08587650a8e0d1c0118021061a0684432886b10c6226c45688f10f321c04018c02d08fa15949e8402d812a1f2c56a4021801a067400380050036042c3b2854707760d1c01086bd10d6218c45688f1018e00c427f4021801a06ac00380050036042c3b28547068e0674011836b056e0ad401080c71152229c48288b311e239941378799075e00ae331874a80430034003800500361d942a38347033a008406c893b0e05008600680070046067401883fa800b003402c80050056062c0ce80650042079c061853715aa1714149808b15ba0d54466806f034a017c08380e50caa2b6a010c42b001a0f7402c8021087a0fc40e3800d085610f41ee802107e2062c0158ad500ca016400c819d000e008c185933d067a234448a89051cca2bac0f28147008a00340ce800700462b544688915120a399457581790f3e0e4415a829d007a0da2015c42b001a00b40cb805907ba008400c8005031610f41f8806703ce00ac145800d000e067412d818703ca0ed41618027231100ae00683dd004200640328197005a019c0f38395033a001c01183e510e622044428883020e241440388051cca2c0c0c383b52b2e026c0158af51c7e1d846ff4067801a067400380230526023c4428807030e0fe2016c19700fa00b2032c3dd0042062c1844059801a019402c802107ba062c0ce821b032e0bea032c00d0856079402c83dd0042062c21e819d0612065c0a28af1089e13040c3800d033a1b2cacb870911c24534a518e3b020e026c57a4059801a10ac010818b087a0674003802315aa2bb456c82910d96542448a89051cca2bac0f2814505da1304acb8420806b001c0288af4804300840cb8034807b061c0134021801a0674003802307ba062c21e82c104363994487880b1212218448188630b4227140028ad5077e01f456d87fd06861d2409d80f503ce0a2c23a83d9135a014418582b50cce51eca67810701ae06e4032810511760c1c3ac81cf26fa00f408f8128800b062c00281970042011603e8ada804300340ce800700460f740c58005087a0084160821b1cca243c405890310c616841df9537016204ec07a828b08ea4c3c30e80510eb2106c039957d06150086215800d000a065c1ee818b087a067418483f1030e01f456d8343008a026c08395e503d20082022c42b001a0f740c58005032e01f456d8343033a10f41f881872b2e0c242e2830b066a33cc083874709ca01e2002c42b001a10f41ee803507e2062c1848019000e1a2c058819d04b6061c0f283b52b2e0b0c0138e3f0e8e08d4083800d087a0164272800501c2110c09b88c2800b10ac205800d016e195c0388004806b003403e8af3031600b421e819d000e008c160821b1cca1d24484890f100a202c07a8af104464c3c176875905ed00b61a18af2805700340ce8687053e13043854021a84213fa003c0af089a001c1ee804f004205ac23381bb0056003421580eb087a021401687f3034e05ec35d402b801a04340024021885600340b58467000e0f740dd802100d2113416484e713b609ecabb8365019a1b9414d800504aa18bc1274021887a0f740bd81a6800f001c226842b0676001e057800d000e00ac0ce9597006a2d7c0108107087a2b1400c82ad132232dc1204035800e00d43b88301000e00ac01a8121158a27cc3d280b9015e0b144e34035815e001c015843d158a0b14215800d07ae1134121816b08ce06c43d284f301be13c49a8846b000a0b24abb8b53011a085410c834d061d00ae03580af089a05ac0338021020e) (ReplayFast.packedGroup 6 0x14cacb4017832a2bda008c00d000200140038023033a004400e8adf003e005c5ae94730c11005e006842b003e001c01180050022007456f85a3002e10f4000819d03ca051c3af8187004e1aacacb944f0ad6245448b8747104a201471f836709fe0e3c1da8b3305aa015c0c2401f80021f0c00c4011820e003400b8001000a06740c3809b15ee2d0cacb876111a2245c402801100aa0ccc3ca874708650046215800d000a2bdc000801f03ca005c0c3809b16861d840ce9597000e10f40a380270b8a028401180110d2a2c341da8e3f0e8e33cc19c86d3166500460068187004e384c8688529016e004200fc001000a001c0c58017030e026c5a187c30ec2017200bc00d085610f400087c307e1000600680070046007c000802103262e242d0819d0d22002400d822300562d043a483450026005c1cb402b803e000400381170012060400d4021803e00040108b890756557c00f800101de012a010c00d0856007c0ce8007004600845a8802b15da1824484880500020024111801b067e051c1f580ef0a76565c08987988057007c00380230b420004a6e811701ae289c5a04021801a10ac00f819d000e0004011858715da1824485880707d6003400f819d000e008c2d086910002002400d9597146602d41458040803f000400f818f0d32003400380010012006c181801f0ee2041c2a387590742100c0c7819d03d61a7435f80b100420b2c78c812505b90086006800701621afc34e81cb1e31007e00680010742100c1e9818f000e008c0ce801f03d61a7435f80b1070a00845758b2d169e072c0bb839f112a087c6888845281a2ffc59f4021801a001c0588023033a52e478c890b1446201c14780b307f1007e0988000802b2bac0ca8b02800300145af8001002a00040038337037900060068005000e008c0ce8b5d003e2b7c304890b100e0084097800d000e008c0ce800516ba1a441e58a330d562b1414581070002020c0438060804300340028b5d033a001c011869100422b1421e802b2b2e00b4013807d00c2443c8cd80e1009100b60068063222d00ae002802101762b12010c005055a007e006800501a2001c0c5801b0026008c0ce8b5d0d2232dc599824104ca005e0969596802714ec17683ca800b001c002801b0056066c581800d00260084226819d000e008c3488e65229e28ca009c00d005606740038005003600840dd8107089a565c01c801f05260a440f3801316a201445974013801a067414981e705220084226801f00260a843258649135a0c8c58f4013801a067414981e7005600842269597000e039c0dd80050036008c00b8441004e44140cd81a10d22004c5754017801a039c00b9108805700340ce8007000a006c01081bb020e1134acb803907ba066c582803f05a500862158223028e001c002801b068e0084083802b033600dc2a3801f07ba00c40ea802d001a001c34e82b104ba1afc006819d2102443c0f8820903fa565c80a8ee31fca011c0e9802f27b500b6145801f160600b41de803515e100c6006802b051600840838007000a006c1ee87f30076079c01e83b51c7e1d1c0188347006500ee003800500360d1c1c9819b10e62c12015c00d000e001400d8021020e151c1a3819d004600ac118829307261a540cd905310e6412c35f81d5160900ae006819d006e0084083802b02a21362015c00d03ce00dc0038005003600840838547033a008c0218045222e443c348803b03aa06840158aea808b003401b8007000a006c01081070a8e06741cc95970dfa061c87d4013996e004c2274043801a067400381e7091a00dc002801b0042041c2a380432b2e1be43808045016601340c390fc809b10ac111818726e239042dc8456808b02cc006818721fa44043bf931321fd010e0038005003600840838547217200de215803705dd00e61a38038806f00340938021020e18d43038605006e192c32686490c9e0114026800d041e001c0ce866d0416010a026c00d000e001400d8547003e0d1c0ce802320f242147fd90810eba06ac347868906c620ec96340458856088c0a3803d800e088c026403788560bbc00680370c0a17ec3038007000a006c01081070a8e007c0ce8023030e565c88b910f0d2200ec0ea81f7169d00ee006800700460674002801b0042041c2a3910f0d2a079c88b834707ba1fcc1da8e3f0e8e1e6c478914d294600c201bc00d000e001400d8021020e151c0ce8463030e565c01391168063001c002805b00350086003800500360f74162800d0062139400f8007000a006c0ce83dd004600ec5a78691004202cc0c38723059e10743f987cf097226ec01b403b87ba00c4002803d001a00ec059403d801a1394003801b033a565c1e58443222e00ee03b87f2806300342728007000a006c1a383dd033a1e8c0a880e72b2e0f2c03d8443010243e4725835f00fe0c7401d4021801a0674acb83cb088600f488b401f800e001400d8021020e007c0dd84e5006203bc067803d801a001c0ce95970796009c221910e80630f7400380050062079c01e81bc806300341dd8007000a006c0ce8293005a00c201ec00d000e0eec002801b033a00f4016829103362bc465b8012807b001c01e402b801a0ecc05289d30025007e3438045003e3704006842b0f860f7401081070fe6088c0dd8146803f003400380050036))) (q (ReplayFast.packedGroup 3 0x565c00581070002001400380090036045c0018b3f16060d141f74003801a001c00280010f86002c0258587004e0ea493c8117256e53740ce9597020e1d7c004801b00461a442d0815d00c243445799345017a000c7a9400b837610ac0068005000e002400d819d0016051c1e5857d0886565c88b400b800a001c004802700160a8c030400b801a013c00380050012006c0ce83cb2b2e088c14f80890546392c20080290a5212640054005885600340028107000e004400d822309ca0a7c0dd83a3044a110c009800e800b001c002801915be004400b801a8033003421580070022006c00087c3033a32dc12080191322) (q (ReplayFast.packedGroup 2 0x2c012800d0a4a003c86d8761267a065457a400f800a01b4001400d800a000c1d5819300021f0caaf804a801710ac002800306fa064c4b140038016041c00280010f86001c001800d024a012a006c00d000e0014004801b0002008c0ce800f00ea16840ae8ada801f00140038009002a006a001c00d033a) (ReplayFast.packedGroup 0 0x97842b000e0014004801b00021f0c001819306fa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35575 : (runProg 6 (evenMask 217) (s35575,get4 s35575 0) p35575).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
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
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 53] [60] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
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
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 58] [12] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [27, 58] [12] 0 0 (by decide))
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
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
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
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h34 h60 h64 h72 h79 h80 h84 h98 h103 h106 h124
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s35575 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3320,(R (R Z7589 u34 34) u98 98),(R u1 Z3 1)⟩,⟨(R u84 Z1028 84),Z4315,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5155,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2509 113),(R Z6532 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u84 Z183 84),Z3615,Z7713,(R u84 Z183 84)⟩,⟨Z1196,Z4556,Z1196,Z1196⟩,⟨Z1953,Z5623,Z1953,Z1953⟩,⟨(R u113 Z2714 113),Z6748,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u106 Z505 106),Z3868,Z7801,(R u106 Z505 106)⟩,⟨Z1370,(R (R (R Z4780 u8 8) u72 72) u79 79),Z1370,Z1370⟩,⟨(R u106 Z2185 106),(R (R Z6062 u34 34) u98 98),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨Z2859,Z6979,Z2859,Z2859⟩⟩,⟨⟨Z671,Z4063,Z671,Z671⟩,⟨(R u93 Z1493 93),(R (R Z4896 u8 8) u72 72),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2316 109),Z6288,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u60 Z3055 60),(R (R Z7322 u34 34) u98 98),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3422,(R (R Z7633 u34 34) u98 98),(R u65 Z30 65)⟩,⟨(R u29 Z1057 29),Z4363,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1799,(R Z5258 u79 79),Z1799,Z1799⟩,⟨(R u49 Z2527 49),(R (R Z6564 u34 34) u98 98),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z283,Z3677,(R (R Z7736 u34 34) u98 98),Z283⟩,⟨Z1231,Z4679,Z1231,Z1231⟩,⟨(R u103 Z2010 103),Z5755,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2769,(R (R Z6808 u34 34) u98 98),Z2769,Z2769⟩⟩,⟨⟨Z548,(R (R Z3975 u8 8) u72 72),Z7830,Z548⟩,⟨Z1402,(R (R Z4815 u8 8) u72 72),Z1402,Z1402⟩,⟨Z2223,Z6114,Z2223,Z2223⟩,⟨Z2877,Z7060,Z2877,Z2877⟩⟩,⟨⟨(R u16 Z789 16),(R Z4122 u79 79),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u29 Z1509 29),Z4955,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2337 45),Z6392,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R (R Z7354 u34 34) u98 98),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨Z88,Z3505,Z7654,Z88⟩,⟨Z1119,Z4434,Z1119,Z1119⟩,⟨(R Z1839 u34 34),Z5455,(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨(R u49 Z2588 49),Z6604,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z326 u39 39),Z3762,(R (R Z7752 u34 34) u98 98),(R Z326 u39 39)⟩,⟨(R u93 Z1293 93),(R (R Z4738 u8 8) u72 72),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2030,Z5976,Z2030,Z2030⟩,⟨Z2785,(R (R Z6842 u34 34) u98 98),Z2785,Z2785⟩⟩,⟨⟨(R u16 Z572 16),(R (R Z4007 u8 8) u72 72),(R u16 Z572 16),(R u16 Z572 16)⟩,⟨Z1425,(R (R Z4837 u8 8) u72 72),Z1425,Z1425⟩,⟨Z2249,Z6160,Z2249,Z2249⟩,⟨(R u113 Z2933 113),(R (R Z7131 u34 34) u98 98),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z907 u20 20),Z4182,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u29 Z1557 29),Z5011,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2394 45),Z6434,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3209,(R Z7387 u64 64),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3566,(R Z7684 u64 64),(R u65 Z127 65)⟩,⟨Z1154,Z4498,Z1154,Z1154⟩,⟨(R Z1870 u98 98),Z5528,(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨(R u60 Z2633 60),Z6664,(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨(R Z485 u42 42),Z3826,Z7773,(R Z485 u42 42)⟩,⟨Z1341,(R (R Z4758 u8 8) u72 72),Z1341,Z1341⟩,⟨Z2073,Z6012,Z2073,Z2073⟩,⟨Z2828,Z6863,Z2828,Z2828⟩⟩,⟨⟨Z599,(R (R Z4035 u8 8) u72 72),Z599,Z599⟩,⟨(R u29 Z1469 29),(R (R Z4859 u8 8) u72 72),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2286,Z6240,Z2286,Z2286⟩,⟨(R u60 Z3006 60),Z7235,(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨(R u84 Z970 84),(R Z4212 u79 79),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u16 Z1620 16),Z5093,(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨Z2472,Z6480,Z2472,Z2472⟩,⟨Z3294,Z7532,Z3294,Z3294⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3337,(R (R Z7593 u34 34) u98 98),(R u1 Z18 1)⟩,⟨(R u84 Z1032 84),Z4320,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5209 u79 79),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2513 113),(R (R Z6540 u34 34) u98 98),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3620,Z7719,(R u65 Z221 65)⟩,⟨Z1200,Z4584,Z1200,Z1200⟩,⟨Z1966,Z5658,Z1966,Z1966⟩,⟨Z2737,Z6757,Z2737,Z2737⟩⟩,⟨⟨Z519,Z3876,(R Z7807 u64 64),Z519⟩,⟨Z1382,(R (R Z4800 u8 8) u72 72),Z1382,Z1382⟩,⟨Z2189,Z6070,Z2189,Z2189⟩,⟨(R Z2865 u64 64),(R (R Z6994 u34 34) u98 98),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R Z719 u80 80),Z4074,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1497 93),(R (R Z4903 u8 8) u72 72),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2320 109),Z6360,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u60 Z3062 60),(R (R Z7333 u34 34) u98 98),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩⟩,⟨⟨⟨Z35,Z3460,Z7639,Z35⟩,⟨(R u93 Z1082 93),Z4374,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1815,(R Z5266 u79 79),Z1815,Z1815⟩,⟨(R u113 Z2550 113),Z6572,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z293,Z3718,(R (R (R Z7740 u34 34) u64 64) u98 98),Z293⟩,⟨(R u84 Z1238 84),Z4702,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u103 Z2015 103),Z5781,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2773,Z6820,Z2773,Z2773⟩⟩,⟨⟨(R Z560 u79 79),(R (R Z3980 u8 8) u72 72),(R Z7839 u64 64),(R Z560 u79 79)⟩,⟨Z1408,(R (R Z4821 u8 8) u72 72),Z1408,Z1408⟩,⟨Z2230,Z6128,Z2230,Z2230⟩,⟨Z2882,(R (R Z7097 u34 34) u98 98),Z2882,Z2882⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4132,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1529 93),Z4962,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2357 109),Z6404,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7360 u34 34) u98 98),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3530,Z7667,(R u1 Z92 1)⟩,⟨Z1134,Z4450,Z1134,Z1134⟩,⟨Z1852,Z5467,Z1852,Z1852⟩,⟨(R u113 Z2602 113),(R Z6626 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3774,(R (R Z7757 u34 34) u98 98),(R u1 Z408 1)⟩,⟨Z1309,(R (R Z4742 u8 8) u72 72),Z1309,Z1309⟩,⟨Z2047,Z5984,Z2047,Z2047⟩,⟨Z2791,(R (R Z6846 u34 34) u98 98),Z2791,Z2791⟩⟩,⟨⟨(R u16 Z576 16),(R (R Z4012 u8 8) u72 72),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R Z1434 u20 20),(R (R Z4843 u8 8) u72 72),(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R u60 Z2259 60),Z6178,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R u60 Z2959 60),Z7137,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u84 Z923 84),Z4188,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u29 Z1567 29),Z5019,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6451,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨(R Z3234 u64 64),(R (R Z7502 u34 34) u98 98),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨Z139,Z3577,(R (R Z7689 u34 34) u98 98),Z139⟩,⟨Z1165,Z4512,Z1165,Z1165⟩,⟨(R u109 Z1905 109),Z5549,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2660,Z6680,Z2660,Z2660⟩⟩,⟨⟨Z491,Z3830,Z7779,Z491⟩,⟨Z1349,(R (R Z4764 u8 8) u72 72),Z1349,Z1349⟩,⟨(R u109 (R u106 Z2116 106) 109),Z6020,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R u103 Z2832 103),Z6870,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z607,(R (R Z4043 u8 8) u72 72),Z607,Z607⟩,⟨(R u29 Z1474 29),(R (R Z4866 u8 8) u72 72),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2299 45),Z6248,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3037,(R Z7247 u64 64),Z3037,Z3037⟩⟩,⟨⟨(R u84 Z1016 84),(R Z4231 u79 79),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1639,Z5105,Z1639,Z1639⟩,⟨Z2482,Z6488,Z2482,Z2482⟩,⟨Z3304,(R Z7551 u64 64),Z3304,Z3304⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3353,Z7598,(R u65 Z22 65)⟩,⟨(R u84 Z1036 84),Z4331,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1774,(R Z5223 u79 79),Z1774,Z1774⟩,⟨(R u113 Z2517 113),(R (R Z6548 u34 34) u98 98),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3651,(R Z7726 u64 64),(R u65 Z239 65)⟩,⟨Z1210,Z4606,Z1210,Z1210⟩,⟨Z1974,Z5671,Z1974,Z1974⟩,⟨Z2748,(R (R Z6769 u34 34) u98 98),Z2748,Z2748⟩⟩,⟨⟨Z529,Z3880,Z7819,Z529⟩,⟨Z1388,(R (R Z4804 u8 8) u72 72),Z1388,Z1388⟩,⟨Z2209,Z6083,Z2209,Z2209⟩,⟨Z2869,Z7016,Z2869,Z2869⟩⟩,⟨⟨(R u16 Z729 16),Z4104,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u29 Z1501 29),Z4911,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2324 109),Z6368,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u60 Z3072 60),Z7341,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3491,(R (R Z7644 u34 34) u98 98),(R u1 Z41 1)⟩,⟨Z1095,Z4386,Z1095,Z1095⟩,⟨Z1825,Z5426,Z1825,Z1825⟩,⟨(R u113 Z2557 113),Z6580,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z297 u72 72),Z3733,(R (R Z7744 u34 34) u98 98),(R Z297 u72 72)⟩,⟨(R Z1251 u72 72),Z4718,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u103 Z2022 103),Z5816,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2777,Z6830,Z2777,Z2777⟩⟩,⟨⟨(R Z564 u79 79),(R (R Z3990 u8 8) u72 72),(R Z7847 u64 64),(R Z564 u79 79)⟩,⟨Z1412,(R (R Z4826 u8 8) u72 72),Z1412,Z1412⟩,⟨Z2237,Z6138,Z2237,Z2237⟩,⟨Z2886,Z7110,Z2886,Z2886⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4147,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1533 93),Z4980,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 (R u106 Z2361 106) 109),Z6414,(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨(R Z3181 u64 64),(R Z7369 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3536,Z7671,(R u1 Z103 1)⟩,⟨Z1140,Z4463,Z1140,Z1140⟩,⟨Z1862,Z5472,Z1862,Z1862⟩,⟨(R u113 Z2612 113),Z6638,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3799,(R (R Z7761 u34 34) u98 98),(R u65 Z446 65)⟩,⟨Z1321,(R (R Z4749 u8 8) u72 72),Z1321,Z1321⟩,⟨(R u103 Z2058 103),(R (R Z5992 u34 34) u98 98),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u103 Z2816 103),Z6850,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z580,(R (R Z4026 u8 8) u72 72),Z580,Z580⟩,⟨(R u84 Z1444 84),(R (R Z4848 u8 8) u72 72),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u106 Z2270 106),(R (R Z6194 u34 34) u98 98),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u106 Z2989 106),Z7154,(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨Z954,(R Z4198 u79 79),Z954,Z954⟩,⟨(R u93 Z1581 93),(R Z5058 u79 79),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6458,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3245,Z7520,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3589,(R (R Z7694 u34 34) u98 98),(R Z165 u20 20)⟩,⟨Z1178,Z4520,Z1178,Z1178⟩,⟨(R u109 Z1917 109),Z5593,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u84 Z2667 84),Z6704,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨Z497,Z3858,Z7783,Z497⟩,⟨Z1356,(R (R (R Z4770 u8 8) u72 72) u79 79),Z1356,Z1356⟩,⟨(R u106 Z2165 106),Z6030,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨Z2841,Z6927,Z2841,Z2841⟩⟩,⟨⟨(R Z616 u80 80),(R (R Z4048 u8 8) u72 72),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1485 93),(R (R Z4872 u8 8) u72 72),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2305 45),Z6258,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3044,(R (R Z7251 u34 34) u98 98),Z3044,Z3044⟩⟩,⟨⟨(R u84 Z1020 84),(R Z4240 u79 79),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1647,Z5138,Z1647,Z1647⟩,⟨(R Z2486 u80 80),Z6504,(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨(R Z3311 u124 124),(R (R Z7568 u34 34) u98 98),(R Z3311 u124 124),(R Z3311 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3375,Z7616,(R u65 Z26 65)⟩,⟨(R u84 Z1040 84),Z4350,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1789,(R Z5236 u79 79),Z1789,Z1789⟩,⟨Z2522,(R (R Z6556 u34 34) u98 98),Z2522,Z2522⟩⟩,⟨⟨Z267,Z3671,(R Z7732 u64 64),Z267⟩,⟨(R (R Z1226 u8 8) u20 20),Z4615,(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨(R u103 Z2006 103),Z5708,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨Z2762,(R Z6778 u64 64),Z2762,Z2762⟩⟩,⟨⟨Z541,Z3884,Z7823,Z541⟩,⟨Z1394,(R (R Z4811 u8 8) u72 72),Z1394,Z1394⟩,⟨Z2213,Z6096,Z2213,Z2213⟩,⟨Z2873,(R Z7030 u64 64),Z2873,Z2873⟩⟩,⟨⟨(R u16 Z781 16),Z4115,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u29 Z1505 29),(R Z4926 u79 79),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2329,Z6384,Z2329,Z2329⟩,⟨(R (R u60 Z3077 60) u64 64),Z7347,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3498,(R (R Z7650 u34 34) u98 98),(R u65 Z64 65)⟩,⟨Z1108,Z4414,Z1108,Z1108⟩,⟨Z1835,Z5439,Z1835,Z1835⟩,⟨(R u49 Z2577 49),Z6592,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z321 u8 8),Z3739,(R (R Z7748 u34 34) u98 98),(R Z321 u8 8)⟩,⟨(R u93 Z1281 93),(R (R Z4733 u8 8) u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u103 Z2026 103),Z5954,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2781,(R Z6838 u64 64),Z2781,Z2781⟩⟩,⟨⟨Z568,(R (R Z3998 u8 8) u72 72),Z568,Z568⟩,⟨(R u60 Z1417 60),(R (R Z4832 u8 8) u72 72),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2241,Z6148,Z2241,Z2241⟩,⟨Z2892,Z7119,Z2892,Z2892⟩⟩,⟨⟨Z883,Z4156,Z883,Z883⟩,⟨Z1553,Z5002,Z1553,Z1553⟩,⟨(R u109 Z2365 109),Z6422,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3199,Z7381,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3547,Z7678,(R u65 Z117 65)⟩,⟨Z1145,Z4475,Z1145,Z1145⟩,⟨(R Z1866 u98 98),Z5508,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u113 Z2616 113),Z6648,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z465,Z3818,(R (R (R Z7767 u34 34) u64 64) u98 98),Z465⟩,⟨Z1327,(R (R Z4754 u8 8) u72 72),Z1327,Z1327⟩,⟨(R u103 Z2064 103),Z6000,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u103 Z2821 103),Z6857,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u16 Z584 16),(R (R Z4031 u8 8) u72 72),(R u16 Z584 16),(R u16 Z584 16)⟩,⟨Z1451,(R (R Z4854 u8 8) u72 72),Z1451,Z1451⟩,⟨Z2277,Z6218,Z2277,Z2277⟩,⟨Z2999,(R Z7187 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R Z960 u20 20),(R Z4206 u79 79),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u93 Z1594 93),(R Z5068 u79 79),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R Z2456 u64 64),Z6468,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3261,(R (R Z7525 u34 34) u98 98),Z3261,Z3261⟩⟩⟩,⟨⟨⟨Z176,Z3595,Z7698,Z176⟩,⟨Z1191,Z4540,Z1191,Z1191⟩,⟨(R Z1946 u34 34),Z5606,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨(R u49 Z2682 49),Z6717,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u106 Z501 106),Z3862,Z7797,(R u106 Z501 106)⟩,⟨Z1360,(R (R (R Z4774 u8 8) u72 72) u79 79),Z1360,Z1360⟩,⟨(R u106 Z2175 106),Z6048,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨Z2847,Z6964,Z2847,Z2847⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4054 u79 79),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1489 93),(R (R Z4890 u8 8) u72 72),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2312 45),Z6270,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3049 u124 124),Z7272,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u84 Z1024 84),(R Z4250 u79 79),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R Z1655 u80 80),Z5146,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2505 49),Z6524,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3316 u124 124),(R Z7577 u64 64),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3328,(R (R Z7590 u34 34) u98 98),(R u1 Z4 1)⟩,⟨(R u84 Z1029 84),Z4316,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5156,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2510 113),(R (R Z6534 u34 34) u98 98),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u84 Z187 84),Z3616,Z7715,(R u84 Z187 84)⟩,⟨Z1197,Z4567,Z1197,Z1197⟩,⟨Z1954,Z5645,Z1954,Z1954⟩,⟨(R u113 Z2720 113),Z6753,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z506,Z3873,(R Z7802 u64 64),Z506⟩,⟨Z1375,(R (R (R Z4782 u8 8) u72 72) u79 79),Z1375,Z1375⟩,⟨(R u106 (R Z2186 u98 98) 106),(R (R Z6064 u34 34) u98 98),(R u106 (R Z2186 u98 98) 106),(R u106 (R Z2186 u98 98) 106)⟩,⟨(R Z2861 u64 64),Z6983,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u16 Z682 16),Z4066,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u93 Z1494 93),(R (R Z4897 u8 8) u72 72),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2317 109),Z6350,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u60 Z3056 60),Z7323,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3427,Z7636,(R u65 Z31 65)⟩,⟨(R u93 Z1070 93),Z4364,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u103 Z1808 103),(R Z5259 u79 79),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2529 49),(R (R (R Z6566 u34 34) u64 64) u98 98),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z290,Z3689,(R (R Z7737 u34 34) u98 98),Z290⟩,⟨(R u84 Z1232 84),Z4686,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R u103 Z2011 103),Z5774,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨Z2770,Z6809,Z2770,Z2770⟩⟩,⟨⟨Z554,(R (R Z3976 u8 8) u72 72),(R Z7831 u64 64),Z554⟩,⟨Z1404,(R (R Z4816 u8 8) u72 72),Z1404,Z1404⟩,⟨Z2224,Z6118,Z2224,Z2224⟩,⟨Z2878,(R Z7067 u64 64),Z2878,Z2878⟩⟩,⟨⟨(R u16 Z790 16),(R Z4123 u79 79),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u29 Z1510 29),Z4956,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2338 45),Z6396,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7355 u34 34) u98 98),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3506,Z7658,(R u1 Z89 1)⟩,⟨Z1120,Z4435,Z1120,Z1120⟩,⟨Z1849,Z5459,Z1849,Z1849⟩,⟨(R u49 Z2589 49),Z6606,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u103 Z342 103),Z3763,(R (R (R Z7753 u34 34) u64 64) u98 98),(R u103 Z342 103)⟩,⟨(R u93 Z1299 93),(R (R Z4739 u8 8) u72 72),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2041,Z5978,Z2041,Z2041⟩,⟨Z2786,(R (R Z6843 u34 34) u98 98),Z2786,Z2786⟩⟩,⟨⟨Z573,(R (R Z4008 u8 8) u72 72),Z573,Z573⟩,⟨(R u60 Z1426 60),(R (R Z4838 u8 8) u72 72),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u60 Z2250 60),Z6162,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u113 Z2934 113),(R (R Z7132 u34 34) u98 98),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u84 Z920 84),Z4183,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u29 Z1564 29),Z5012,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2395 45),Z6436,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3211,(R Z7394 u64 64),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3572,Z7685,(R u65 Z128 65)⟩,⟨Z1155,Z4500,Z1155,Z1155⟩,⟨Z1871,Z5531,Z1871,Z1871⟩,⟨(R u60 Z2639 60),Z6666,(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩,⟨⟨Z486,Z3827,Z7776,Z486⟩,⟨Z1345,(R (R Z4759 u8 8) u72 72),Z1345,Z1345⟩,⟨(R Z2082 u72 72),Z6014,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨(R u103 Z2829 103),Z6864,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z600,(R (R Z4036 u8 8) u72 72),Z600,Z600⟩,⟨(R u29 Z1471 29),(R (R Z4862 u8 8) u72 72),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R Z2293 u124 124),Z6242,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R u60 Z3007 60),(R Z7237 u64 64),(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨Z979,(R Z4214 u79 79),Z979,Z979⟩,⟨(R u16 Z1623 16),Z5097,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨Z2473,Z6482,Z2473,Z2473⟩,⟨Z3298,Z7546,Z3298,Z3298⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3339,(R (R Z7595 u34 34) u98 98),(R u65 Z19 65)⟩,⟨(R u84 Z1033 84),Z4322,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5211 u79 79),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2514 113),(R (R Z6542 u34 34) u98 98),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3642,Z7720,(R u65 Z226 65)⟩,⟨Z1201,Z4586,Z1201,Z1201⟩,⟨Z1970,Z5661,Z1970,Z1970⟩,⟨Z2742,(R Z6763 u64 64),Z2742,Z2742⟩⟩,⟨⟨Z522,Z3877,Z7809,Z522⟩,⟨Z1383,(R (R Z4801 u8 8) u72 72),Z1383,Z1383⟩,⟨Z2197,Z6074,Z2197,Z2197⟩,⟨(R Z2866 u64 64),(R (R Z6995 u34 34) u98 98),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R Z720 u80 80),Z4080,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1498 93),Z4906,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2321 109),(R (R Z6362 u34 34) u98 98),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u60 Z3066 60),Z7334,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3465,Z7640,(R u1 Z36 1)⟩,⟨(R u93 Z1083 93),Z4375,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1818,(R Z5306 u79 79),Z1818,Z1818⟩,⟨(R u113 Z2552 113),Z6574,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3719,(R (R Z7741 u34 34) u98 98),(R Z294 u72 72)⟩,⟨(R u84 Z1240 84),Z4706,(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨(R u103 Z2016 103),Z5782,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2774,Z6823,Z2774,Z2774⟩⟩,⟨⟨(R Z561 u79 79),(R (R (R Z3982 u8 8) u72 72) u79 79),Z7840,(R Z561 u79 79)⟩,⟨Z1409,(R (R Z4822 u8 8) u72 72),Z1409,Z1409⟩,⟨Z2232,(R (R Z6130 u34 34) u98 98),Z2232,Z2232⟩,⟨Z2883,Z7100,Z2883,Z2883⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4134,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1530 93),Z4964,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2358 109),Z6408,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3158,(R (R (R Z7361 u34 34) u64 64) u98 98),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3531,Z7668,(R u1 Z100 1)⟩,⟨Z1137,Z4454,Z1137,Z1137⟩,⟨Z1853,Z5468,Z1853,Z1853⟩,⟨(R u113 Z2603 113),Z6630,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3793,(R (R (R Z7758 u34 34) u64 64) u98 98),(R u65 Z434 65)⟩,⟨Z1311,(R (R Z4745 u8 8) u72 72),Z1311,Z1311⟩,⟨(R (R Z2053 u8 8) u39 39),Z5986,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨Z2796,(R (R (R Z6847 u34 34) u64 64) u98 98),Z2796,Z2796⟩⟩,⟨⟨(R u16 Z577 16),(R (R Z4014 u8 8) u72 72),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1440,(R (R Z4844 u8 8) u72 72),Z1440,Z1440⟩,⟨(R u60 Z2261 60),Z6182,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R Z2971 u42 42),Z7146,(R Z2971 u42 42),(R Z2971 u42 42)⟩⟩,⟨⟨Z927,(R Z4194 u79 79),Z927,Z927⟩,⟨(R u29 Z1568 29),Z5025,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2411 109),Z6452,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R Z3235 u64 64),Z7505,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨Z141,Z3578,(R (R Z7690 u34 34) u98 98),Z141⟩,⟨Z1167,Z4515,Z1167,Z1167⟩,⟨(R u109 Z1906 109),Z5550,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u84 Z2661 84),(R Z6688 u64 64),(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨(R u106 Z492 106),Z3842,Z7780,(R u106 Z492 106)⟩,⟨Z1353,(R (R Z4766 u8 8) u72 72),Z1353,Z1353⟩,⟨(R u109 Z2121 109),Z6022,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u103 Z2833 103),(R Z6873 u64 64),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z611,(R (R Z4044 u8 8) u72 72),Z611,Z611⟩,⟨(R u29 Z1477 29),(R (R Z4867 u8 8) u72 72),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2301 45),Z6252,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3038,(R (R Z7248 u34 34) u98 98),Z3038,Z3038⟩⟩,⟨⟨(R u84 Z1017 84),(R Z4234 u79 79),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1641,Z5106,Z1641,Z1641⟩,⟨(R Z2483 u80 80),(R (R Z6494 u34 34) u98 98),(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3305,Z7558,Z3305,Z3305⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3357,Z7612,(R u65 Z23 65)⟩,⟨(R u84 Z1037 84),Z4334,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R Z1786 u39 39),(R Z5224 u79 79),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2518 113),(R (R Z6550 u34 34) u98 98),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z244,Z3654,(R Z7729 u64 64),Z244⟩,⟨Z1216,Z4607,Z1216,Z1216⟩,⟨(R Z1975 u98 98),Z5694,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨Z2749,Z6770,Z2749,Z2749⟩⟩,⟨⟨Z531,Z3881,Z7820,Z531⟩,⟨Z1390,(R (R Z4807 u8 8) u72 72),Z1390,Z1390⟩,⟨Z2210,Z6084,Z2210,Z2210⟩,⟨Z2870,Z7017,Z2870,Z2870⟩⟩,⟨⟨Z750,Z4106,Z750,Z750⟩,⟨(R u29 Z1502 29),Z4916,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2325 109),Z6374,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R u60 Z3073 60) u64 64),Z7344,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3493,(R (R Z7645 u34 34) u98 98),(R u1 Z43 1)⟩,⟨Z1096,Z4388,Z1096,Z1096⟩,⟨Z1826,Z5430,Z1826,Z1826⟩,⟨(R Z2574 u98 98),Z6584,(R Z2574 u98 98),(R Z2574 u98 98)⟩⟩,⟨⟨Z298,Z3735,(R (R Z7745 u34 34) u98 98),Z298⟩,⟨Z1254,Z4719,Z1254,Z1254⟩,⟨(R u103 Z2023 103),Z5868,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2778,Z6831,Z2778,Z2778⟩⟩,⟨⟨Z565,(R (R Z3992 u8 8) u72 72),Z7849,Z565⟩,⟨Z1413,(R (R Z4827 u8 8) u72 72),Z1413,Z1413⟩,⟨Z2238,Z6140,Z2238,Z2238⟩,⟨Z2888,Z7111,Z2888,Z2888⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4148,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1534 93),Z4991,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 (R u106 Z2362 106) 109),Z6416,(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,⟨(R Z3182 u64 64),Z7372,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3540,(R Z7672 u64 64),(R u1 Z104 1)⟩,⟨Z1142,Z4466,Z1142,Z1142⟩,⟨Z1863,Z5477,Z1863,Z1863⟩,⟨(R u113 Z2613 113),Z6640,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3800,(R (R (R Z7762 u34 34) u64 64) u98 98),(R u65 Z447 65)⟩,⟨Z1322,(R (R Z4750 u8 8) u72 72),Z1322,Z1322⟩,⟨(R u103 Z2059 103),Z5994,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2817,Z6851,Z2817,Z2817⟩⟩,⟨⟨Z581,(R (R Z4027 u8 8) u72 72),Z581,Z581⟩,⟨Z1445,(R (R Z4849 u8 8) u72 72),Z1445,Z1445⟩,⟨(R u106 Z2272 106),(R (R Z6196 u34 34) u98 98),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u106 Z2991 106),Z7158,(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨(R Z957 u20 20),(R Z4200 u79 79),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u93 Z1583 93),(R Z5059 u79 79),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2435,Z6460,Z2435,Z2435⟩,⟨Z3246,(R (R Z7522 u34 34) u98 98),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),Z3591,(R (R Z7695 u34 34) u98 98),(R (R Z166 u8 8) u20 20)⟩,⟨Z1181,Z4531,Z1181,Z1181⟩,⟨Z1924,Z5598,Z1924,Z1924⟩,⟨(R u84 Z2670 84),(R Z6708 u64 64),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R u106 Z498 106),Z3859,Z7785,(R u106 Z498 106)⟩,⟨Z1357,(R (R (R Z4771 u8 8) u72 72) u79 79),Z1357,Z1357⟩,⟨(R u106 Z2166 106),Z6034,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z2843,Z6952,Z2843,Z2843⟩⟩,⟨⟨(R Z617 u80 80),Z4050,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1486 93),(R (R Z4874 u8 8) u72 72),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2306 45),Z6260,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3046 u124 124),(R (R (R Z7256 u34 34) u64 64) u98 98),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R u84 Z1021 84),(R Z4246 u79 79),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1650,Z5139,Z1650,Z1650⟩,⟨(R Z2487 u80 80),Z6508,(R Z2487 u80 80),(R Z2487 u80 80)⟩,⟨(R Z3312 u124 124),Z7571,(R Z3312 u124 124),(R Z3312 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3382,Z7621,(R u65 Z27 65)⟩,⟨(R u84 Z1041 84),Z4354,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨(R Z1791 u39 39),(R Z5238 u79 79),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2523 49),(R (R Z6558 u34 34) u98 98),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z270 u8 8),Z3672,(R (R Z7733 u34 34) u98 98),(R Z270 u8 8)⟩,⟨(R (R Z1227 u8 8) u20 20),Z4616,(R (R Z1227 u8 8) u20 20),(R (R Z1227 u8 8) u20 20)⟩,⟨(R u103 Z2007 103),Z5715,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2763,(R (R Z6796 u34 34) u98 98),Z2763,Z2763⟩⟩,⟨⟨Z542,Z3885,Z7824,Z542⟩,⟨Z1395,(R (R Z4812 u8 8) u72 72),Z1395,Z1395⟩,⟨Z2214,(R Z6098 u64 64),Z2214,Z2214⟩,⟨Z2874,(R Z7033 u64 64),Z2874,Z2874⟩⟩,⟨⟨(R u16 Z783 16),Z4116,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u29 Z1506 29),(R Z4927 u79 79),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2331 45),Z6386,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R (R u60 Z3078 60) u64 64),Z7351,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3500,(R (R (R Z7651 u34 34) u64 64) u98 98),(R u65 Z66 65)⟩,⟨Z1111,Z4418,Z1111,Z1111⟩,⟨Z1836,Z5441,Z1836,Z1836⟩,⟨(R u49 Z2578 49),Z6594,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z3756,(R (R Z7749 u34 34) u98 98),(R (R Z322 u8 8) u39 39)⟩,⟨(R u93 Z1286 93),(R (R (R Z4734 u8 8) u72 72) u79 79),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u103 Z2027 103),Z5958,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2782,(R (R Z6839 u34 34) u98 98),Z2782,Z2782⟩⟩,⟨⟨Z569,(R (R Z3999 u8 8) u72 72),Z569,Z569⟩,⟨Z1419,(R (R Z4833 u8 8) u72 72),Z1419,Z1419⟩,⟨Z2242,Z6154,Z2242,Z2242⟩,⟨Z2893,(R (R Z7128 u34 34) u98 98),Z2893,Z2893⟩⟩,⟨⟨(R Z904 u20 20),Z4167,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u29 Z1554 29),Z5003,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2383 45),Z6424,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3205,(R Z7382 u64 64),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3550,Z7679,(R u65 Z118 65)⟩,⟨Z1147,Z4491,Z1147,Z1147⟩,⟨(R Z1867 u98 98),Z5510,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R u113 Z2617 113),(R Z6649 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z471,Z3821,(R (R (R Z7768 u34 34) u64 64) u98 98),Z471⟩,⟨Z1329,(R (R Z4755 u8 8) u72 72),Z1329,Z1329⟩,⟨Z2067,Z6002,Z2067,Z2067⟩,⟨Z2822,Z6858,Z2822,Z2822⟩⟩,⟨⟨Z585,(R (R Z4032 u8 8) u72 72),Z585,Z585⟩,⟨(R u84 Z1453 84),(R (R Z4855 u8 8) u72 72),(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u106 Z2279 106),Z6222,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R u60 Z3000 60),Z7212,(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩,⟨⟨(R u84 Z967 84),(R Z4208 u79 79),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R Z1604 u79 79),(R Z5071 u79 79),(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨Z2466,Z6470,Z2466,Z2466⟩,⟨Z3263,(R (R Z7526 u34 34) u98 98),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3596,Z7703,(R u84 Z177 84)⟩,⟨Z1192,Z4548,Z1192,Z1192⟩,⟨(R Z1947 u34 34),Z5607,(R Z1947 u34 34),(R Z1947 u34 34)⟩,⟨Z2705,Z6719,Z2705,Z2705⟩⟩,⟨⟨Z502,Z3863,Z7798,Z502⟩,⟨Z1362,(R (R (R Z4775 u8 8) u72 72) u79 79),Z1362,Z1362⟩,⟨(R u106 Z2178 106),Z6050,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z2850,(R (R Z6972 u34 34) u98 98),Z2850,Z2850⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4055 u79 79),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1490 93),(R (R Z4892 u8 8) u72 72),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2313 109),Z6272,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3050 u124 124),(R Z7289 u64 64),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R u84 Z1025 84),(R Z4251 u79 79),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R Z1656 u80 80),Z5148,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2506 113),Z6525,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3317,Z7581,Z3317,Z3317⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3333,(R (R Z7591 u34 34) u98 98),(R u1 Z5 1)⟩,⟨(R u84 Z1030 84),Z4318,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5185,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2511 113),(R (R Z6536 u34 34) u98 98),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z189 u72 72),Z3617,Z7716,(R Z189 u72 72)⟩,⟨Z1198,Z4576,Z1198,Z1198⟩,⟨Z1964,Z5648,Z1964,Z1964⟩,⟨Z2731,(R (R Z6754 u34 34) u98 98),Z2731,Z2731⟩⟩,⟨⟨Z512,Z3874,Z7803,Z512⟩,⟨Z1380,(R (R (R Z4783 u8 8) u72 72) u79 79),Z1380,Z1380⟩,⟨(R u106 (R Z2187 u98 98) 106),Z6066,(R u106 (R Z2187 u98 98) 106),(R u106 (R Z2187 u98 98) 106)⟩,⟨(R Z2862 u64 64),Z6987,(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨Z696,Z4070,Z696,Z696⟩,⟨(R u93 Z1495 93),(R (R Z4899 u8 8) u72 72),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2318 109),Z6352,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u60 Z3060 60),Z7325,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3452,Z7637,(R u65 Z32 65)⟩,⟨(R u93 Z1076 93),Z4366,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u103 Z1809 103),(R Z5263 u79 79),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2531 49),(R (R (R Z6568 u34 34) u64 64) u98 98),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z291,Z3691,(R (R Z7738 u34 34) u98 98),Z291⟩,⟨(R u84 Z1234 84),Z4687,(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨(R u103 Z2012 103),Z5775,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨Z2771,(R Z6817 u64 64),Z2771,Z2771⟩⟩,⟨⟨Z558,(R (R Z3978 u8 8) u72 72),(R Z7832 u64 64),Z558⟩,⟨Z1406,(R (R Z4817 u8 8) u72 72),Z1406,Z1406⟩,⟨Z2225,Z6120,Z2225,Z2225⟩,⟨Z2880,Z7084,Z2880,Z2880⟩⟩,⟨⟨(R u16 Z793 16),(R Z4124 u79 79),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u93 Z1527 93),Z4957,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2339 45),(R Z6398 u64 64),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7356 u34 34) u98 98),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3527,Z7662,(R u1 Z90 1)⟩,⟨Z1128,Z4446,Z1128,Z1128⟩,⟨Z1850,Z5460,Z1850,Z1850⟩,⟨(R u49 Z2590 49),Z6616,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u103 Z345 103),Z3765,(R (R Z7754 u34 34) u98 98),(R u103 Z345 103)⟩,⟨Z1304,(R (R Z4740 u8 8) u72 72),Z1304,Z1304⟩,⟨Z2042,Z5980,Z2042,Z2042⟩,⟨Z2787,(R (R Z6844 u34 34) u98 98),Z2787,Z2787⟩⟩,⟨⟨Z574,(R (R Z4010 u8 8) u72 72),Z574,Z574⟩,⟨(R u60 Z1429 60),(R (R Z4839 u8 8) u72 72),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2251,Z6164,Z2251,Z2251⟩,⟨Z2942,(R (R Z7133 u34 34) u98 98),Z2942,Z2942⟩⟩,⟨⟨(R u84 Z921 84),Z4184,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u29 Z1565 29),Z5016,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2398 45),Z6440,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R Z3232 u64 64),(R Z7397 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3574,(R Z7686 u64 64),(R u65 Z129 65)⟩,⟨Z1158,Z4506,Z1158,Z1158⟩,⟨(R u45 Z1879 45),Z5546,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u60 Z2645 60),Z6668,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z488,Z3828,Z7777,Z488⟩,⟨Z1347,(R (R Z4762 u8 8) u72 72),Z1347,Z1347⟩,⟨(R u109 (R u106 Z2110 106) 109),Z6016,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R u103 Z2830 103),(R Z6868 u64 64),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z605,(R (R Z4041 u8 8) u72 72),Z605,Z605⟩,⟨(R u29 Z1472 29),(R (R Z4863 u8 8) u72 72),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2297 45),Z6244,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u60 Z3009 60),Z7240,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z980,(R Z4215 u79 79),Z980,Z980⟩,⟨(R Z1628 u64 64),Z5102,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨Z2475,Z6484,Z2475,Z2475⟩,⟨Z3299,Z7547,Z3299,Z3299⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3351,(R (R (R Z7596 u34 34) u64 64) u98 98),(R u65 Z20 65)⟩,⟨(R u84 Z1034 84),Z4328,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1765,(R Z5217 u79 79),Z1765,Z1765⟩,⟨(R u113 Z2515 113),(R (R Z6544 u34 34) u98 98),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3645,Z7721,(R u65 Z227 65)⟩,⟨Z1203,Z4587,Z1203,Z1203⟩,⟨(R Z1971 u98 98),Z5666,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨Z2744,Z6766,Z2744,Z2744⟩⟩,⟨⟨Z524,Z3878,Z7813,Z524⟩,⟨Z1384,(R (R Z4802 u8 8) u72 72),Z1384,Z1384⟩,⟨Z2198,Z6078,Z2198,Z2198⟩,⟨Z2867,(R (R Z6998 u34 34) u98 98),Z2867,Z2867⟩⟩,⟨⟨(R Z721 u80 80),Z4087,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1499 93),Z4907,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2322 109),(R (R Z6364 u34 34) u98 98),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u60 Z3067 60),Z7336,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3488,Z7641,(R u1 Z37 1)⟩,⟨(R u93 Z1088 93),Z4378,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1823,Z5420,Z1823,Z1823⟩,⟨(R u113 Z2553 113),Z6576,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z295 u72 72),Z3722,(R (R Z7742 u34 34) u98 98),(R Z295 u72 72)⟩,⟨Z1242,Z4714,Z1242,Z1242⟩,⟨(R u103 Z2019 103),Z5788,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2775,(R Z6828 u64 64),Z2775,Z2775⟩⟩,⟨⟨Z562,(R (R (R Z3983 u8 8) u72 72) u79 79),(R Z7842 u64 64),Z562⟩,⟨Z1410,(R (R Z4824 u8 8) u72 72),Z1410,Z1410⟩,⟨Z2235,(R (R Z6132 u34 34) u98 98),Z2235,Z2235⟩,⟨Z2884,(R Z7106 u64 64),Z2884,Z2884⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4136,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1531 93),Z4967,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2359 109),(R (R Z6410 u34 34) u98 98),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R Z3179 u64 64),Z7363,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3533,Z7669,(R u1 Z101 1)⟩,⟨Z1138,Z4456,Z1138,Z1138⟩,⟨Z1854,Z5469,Z1854,Z1854⟩,⟨(R u113 Z2604 113),Z6632,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3794,(R (R Z7759 u34 34) u98 98),(R u65 Z440 65)⟩,⟨Z1315,(R (R Z4746 u8 8) u72 72),Z1315,Z1315⟩,⟨(R (R Z2055 u8 8) u39 39),Z5988,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨(R Z2808 u39 39),Z6848,(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨(R u16 Z578 16),(R (R Z4015 u8 8) u72 72),(R u16 Z578 16),(R u16 Z578 16)⟩,⟨(R u84 Z1441 84),(R (R Z4845 u8 8) u72 72),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u60 Z2262 60),Z6186,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨(R u106 Z2978 106),Z7147,(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨Z934,(R Z4195 u79 79),Z934,Z934⟩,⟨(R u29 Z1569 29),Z5027,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z6454 u34 34) u98 98),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3237,Z7509,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),Z3579,(R (R Z7691 u34 34) u98 98),(R (R Z162 u8 8) u20 20)⟩,⟨Z1170,Z4516,Z1170,Z1170⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5583,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u84 Z2664 84),Z6692,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R u106 Z495 106),Z3847,(R Z7781 u64 64),(R u106 Z495 106)⟩,⟨Z1354,(R (R Z4767 u8 8) u72 72),Z1354,Z1354⟩,⟨(R u109 Z2122 109),Z6024,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2835,Z6896,Z2835,Z2835⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z4046 u8 8) u72 72),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1483 29),(R (R Z4870 u8 8) u72 72),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2302 45),(R (R Z6254 u34 34) u98 98),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3042,(R (R Z7249 u34 34) u98 98),Z3042,Z3042⟩⟩,⟨⟨(R u84 Z1018 84),(R Z4236 u79 79),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1643,Z5117,Z1643,Z1643⟩,⟨(R Z2484 u80 80),(R (R Z6496 u34 34) u98 98),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3306,(R Z7565 u64 64),Z3306,Z3306⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3359,Z7613,(R u65 Z24 65)⟩,⟨(R u84 Z1038 84),Z4336,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R Z1787 u39 39),(R Z5230 u79 79),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2519 113),(R (R Z6552 u34 34) u98 98),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z247,Z3656,Z7730,Z247⟩,⟨(R Z1223 u20 20),Z4608,(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨(R Z1976 u98 98),Z5697,(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨Z2750,Z6771,Z2750,Z2750⟩⟩,⟨⟨Z533,Z3882,Z7821,Z533⟩,⟨Z1391,(R (R Z4808 u8 8) u72 72),Z1391,Z1391⟩,⟨Z2211,Z6086,Z2211,Z2211⟩,⟨Z2871,Z7020,Z2871,Z2871⟩⟩,⟨⟨(R u16 Z778 16),Z4107,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u29 Z1503 29),Z4917,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2326 109),Z6378,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R (R u60 Z3074 60) u64 64),Z7345,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3495,(R (R Z7646 u34 34) u98 98),(R u65 Z62 65)⟩,⟨Z1101,Z4402,Z1101,Z1101⟩,⟨Z1827,Z5432,Z1827,Z1827⟩,⟨Z2575,Z6586,Z2575,Z2575⟩⟩,⟨⟨(R Z299 u72 72),Z3737,(R (R Z7746 u34 34) u98 98),(R Z299 u72 72)⟩,⟨(R u29 Z1255 29),Z4730,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 Z2024 103),Z5871,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2779,Z6832,Z2779,Z2779⟩⟩,⟨⟨(R u16 Z566 16),(R (R Z3994 u8 8) u72 72),(R Z7851 u64 64),(R u16 Z566 16)⟩,⟨Z1414,(R (R Z4828 u8 8) u72 72),Z1414,Z1414⟩,⟨Z2239,Z6142,Z2239,Z2239⟩,⟨Z2889,Z7116,Z2889,Z2889⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4151,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1535 93),Z4996,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2363 109),Z6418,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3183,(R Z7376 u64 64),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3545,Z7676,(R u65 Z115 65)⟩,⟨Z1143,Z4467,Z1143,Z1143⟩,⟨Z1864,Z5480,Z1864,Z1864⟩,⟨(R u113 Z2614 113),Z6644,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z455,Z3801,(R (R Z7764 u34 34) u98 98),Z455⟩,⟨Z1323,(R (R (R Z4751 u8 8) u72 72) u79 79),Z1323,Z1323⟩,⟨(R u103 Z2061 103),Z5996,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u103 Z2819 103),(R Z6855 u64 64),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u16 Z582 16),(R (R Z4028 u8 8) u72 72),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u84 Z1447 84),(R (R Z4850 u8 8) u72 72),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨Z2273,Z6210,Z2273,Z2273⟩,⟨(R u106 Z2992 106),(R Z7169 u64 64),(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨(R Z958 u20 20),(R Z4202 u79 79),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u93 Z1590 93),(R Z5063 u79 79),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u16 Z2450 16),Z6464,(R u16 Z2450 16),(R u16 Z2450 16)⟩,⟨Z3258,(R (R Z7523 u34 34) u98 98),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u20 20),Z3593,(R (R (R Z7696 u34 34) u64 64) u98 98),(R (R Z167 u8 8) u20 20)⟩,⟨Z1184,Z4536,Z1184,Z1184⟩,⟨Z1940,Z5599,Z1940,Z1940⟩,⟨(R u84 Z2673 84),(R Z6710 u64 64),(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z499,Z3860,(R Z7786 u64 64),Z499⟩,⟨Z1358,(R (R (R Z4772 u8 8) u72 72) u79 79),Z1358,Z1358⟩,⟨(R u106 Z2172 106),Z6038,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z2844,Z6956,Z2844,Z2844⟩⟩,⟨⟨Z618,Z4051,Z618,Z618⟩,⟨(R u93 Z1487 93),(R (R Z4875 u8 8) u72 72),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2309 45),Z6262,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R Z3047 u124 124),Z7257,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u84 Z1022 84),(R Z4247 u79 79),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R Z1653 u80 80),Z5143,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u49 Z2490 49),Z6512,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z3313 u124 124),Z7575,(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3385,(R Z7629 u64 64),(R u65 Z28 65)⟩,⟨Z1042,Z4356,Z1042,Z1042⟩,⟨(R u103 Z1796 103),(R Z5245 u79 79),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2524 49),(R (R Z6560 u34 34) u98 98),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z281,Z3674,(R (R Z7734 u34 34) u98 98),Z281⟩,⟨(R u84 Z1228 84),Z4619,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u103 Z2008 103),Z5716,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2764,(R Z6805 u64 64),Z2764,Z2764⟩⟩,⟨⟨Z546,Z3886,(R Z7826 u64 64),Z546⟩,⟨Z1396,(R (R Z4813 u8 8) u72 72),Z1396,Z1396⟩,⟨Z2217,Z6106,Z2217,Z2217⟩,⟨Z2875,(R Z7036 u64 64),Z2875,Z2875⟩⟩,⟨⟨(R u16 Z784 16),Z4118,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u29 Z1507 29),(R Z4932 u79 79),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2332 45),Z6388,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7352 u64 64),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3501,Z7652,(R u65 Z67 65)⟩,⟨Z1114,Z4422,Z1114,Z1114⟩,⟨Z1837,Z5445,Z1837,Z1837⟩,⟨(R u49 Z2579 49),Z6596,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z3758,(R (R Z7750 u34 34) u98 98),(R (R Z323 u8 8) u39 39)⟩,⟨(R u93 Z1287 93),(R (R Z4736 u8 8) u72 72),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u103 Z2028 103),Z5962,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2783,(R (R Z6840 u34 34) u98 98),Z2783,Z2783⟩⟩,⟨⟨(R u16 Z570 16),(R (R Z4002 u8 8) u72 72),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u60 Z1420 60),(R (R Z4834 u8 8) u72 72),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2247,Z6156,Z2247,Z2247⟩,⟨(R u113 Z2921 113),(R (R Z7129 u34 34) u98 98),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z905 u20 20),Z4172,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u29 Z1555 29),Z5007,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2385 45),Z6426,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3207,Z7383,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3563,(R Z7681 u64 64),(R u65 Z125 65)⟩,⟨Z1148,Z4492,Z1148,Z1148⟩,⟨(R Z1868 u98 98),Z5522,(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨Z2626,Z6658,Z2626,Z2626⟩⟩,⟨⟨(R Z482 u42 42),Z3823,Z7769,(R Z482 u42 42)⟩,⟨Z1330,(R (R Z4756 u8 8) u72 72),Z1330,Z1330⟩,⟨Z2068,Z6004,Z2068,Z2068⟩,⟨(R u103 Z2823 103),Z6859,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z593,(R (R Z4033 u8 8) u72 72),Z593,Z593⟩,⟨(R u84 Z1456 84),(R (R Z4857 u8 8) u72 72),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u106 Z2281 106),Z6228,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨(R u60 Z3002 60),(R Z7214 u64 64),(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨(R u84 Z968 84),(R Z4210 u79 79),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1606,Z5091,Z1606,Z1606⟩,⟨Z2467,Z6472,Z2467,Z2467⟩,⟨Z3292,(R (R Z7527 u34 34) u98 98),Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3613,Z7707,(R u84 Z181 84)⟩,⟨Z1193,Z4552,Z1193,Z1193⟩,⟨Z1948,Z5612,Z1948,Z1948⟩,⟨(R u113 Z2708 113),Z6724,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u106 Z503 106),Z3864,Z7799,(R u106 Z503 106)⟩,⟨Z1368,(R (R (R Z4778 u8 8) u72 72) u79 79),Z1368,Z1368⟩,⟨(R u106 (R Z2183 u98 98) 106),Z6054,(R u106 (R Z2183 u98 98) 106),(R u106 (R Z2183 u98 98) 106)⟩,⟨Z2853,Z6974,Z2853,Z2853⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4056 u79 79),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1491 93),(R (R Z4893 u8 8) u72 72),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2314 109),Z6278,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3051,(R Z7291 u64 64),Z3051,Z3051⟩⟩,⟨⟨(R u84 Z1026 84),(R Z4252 u79 79),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R Z1657 u80 80),Z5152,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u113 Z2507 113),Z6528,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3318,Z7586,Z3318,Z3318⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3335,(R (R Z7592 u34 34) u98 98),(R u1 Z8 1)⟩,⟨(R u84 Z1031 84),Z4319,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5208 u79 79),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2512 113),(R (R Z6538 u34 34) u98 98),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3619,(R Z7717 u64 64),(R u1 Z195 1)⟩,⟨Z1199,Z4583,Z1199,Z1199⟩,⟨Z1965,Z5653,Z1965,Z1965⟩,⟨Z2734,Z6756,Z2734,Z2734⟩⟩,⟨⟨Z518,Z3875,Z7805,Z518⟩,⟨Z1381,(R (R Z4799 u8 8) u72 72),Z1381,Z1381⟩,⟨(R u106 (R Z2188 u98 98) 106),Z6068,(R u106 (R Z2188 u98 98) 106),(R u106 (R Z2188 u98 98) 106)⟩,⟨(R Z2864 u64 64),(R (R Z6992 u34 34) u98 98),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R Z718 u80 80),Z4071,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1496 93),(R (R Z4900 u8 8) u72 72),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2319 109),Z6356,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u60 Z3061 60),Z7332,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3456,Z7638,(R u65 Z34 65)⟩,⟨(R u93 Z1077 93),Z4370,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u103 Z1810 103),(R Z5264 u79 79),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2549 113),Z6570,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z292,Z3716,(R (R Z7739 u34 34) u98 98),Z292⟩,⟨Z1236,Z4691,Z1236,Z1236⟩,⟨(R u103 Z2013 103),Z5779,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2772,(R (R Z6819 u34 34) u98 98),Z2772,Z2772⟩⟩,⟨⟨(R Z559 u79 79),(R (R Z3979 u8 8) u72 72),(R Z7836 u64 64),(R Z559 u79 79)⟩,⟨Z1407,(R (R Z4820 u8 8) u72 72),Z1407,Z1407⟩,⟨Z2229,Z6124,Z2229,Z2229⟩,⟨Z2881,(R (R Z7085 u34 34) u98 98),Z2881,Z2881⟩⟩,⟨⟨(R u16 Z796 16),Z4130,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u93 Z1528 93),Z4961,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 (R u106 Z2356 106) 109),Z6402,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7357 u34 34) u98 98),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3528,Z7665,(R u1 Z91 1)⟩,⟨Z1131,Z4447,Z1131,Z1131⟩,⟨Z1851,Z5464,Z1851,Z1851⟩,⟨(R u49 Z2591 49),Z6620,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z3767,(R (R Z7756 u34 34) u98 98),(R (R Z347 u72 72) u79 79)⟩,⟨Z1307,(R (R Z4741 u8 8) u72 72),Z1307,Z1307⟩,⟨Z2044,Z5982,Z2044,Z2044⟩,⟨Z2789,(R (R Z6845 u34 34) u98 98),Z2789,Z2789⟩⟩,⟨⟨Z575,(R (R Z4011 u8 8) u72 72),Z575,Z575⟩,⟨(R u60 Z1432 60),(R (R Z4840 u8 8) u72 72),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u60 Z2252 60),Z6170,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z2946,(R (R (R Z7136 u34 34) u64 64) u98 98),Z2946,Z2946⟩⟩,⟨⟨(R u84 Z922 84),Z4187,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u29 Z1566 29),Z5017,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2409 109),Z6444,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R Z3233 u64 64),(R (R Z7491 u34 34) u98 98),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3575,(R (R Z7688 u34 34) u98 98),(R u65 Z130 65)⟩,⟨Z1160,Z4510,Z1160,Z1160⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5547,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R Z2651 u20 20),Z6676,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R u106 Z489 106),Z3829,Z7778,(R u106 Z489 106)⟩,⟨Z1348,(R (R Z4763 u8 8) u72 72),Z1348,Z1348⟩,⟨(R u109 (R u106 Z2115 106) 109),Z6018,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨Z2831,Z6869,Z2831,Z2831⟩⟩,⟨⟨Z606,(R (R Z4042 u8 8) u72 72),Z606,Z606⟩,⟨(R u29 Z1473 29),(R (R Z4864 u8 8) u72 72),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2298 45),Z6246,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3018,Z7241,Z3018,Z3018⟩⟩,⟨⟨Z988,(R Z4219 u79 79),Z988,Z988⟩,⟨Z1637,Z5104,Z1637,Z1637⟩,⟨Z2478,Z6485,Z2478,Z2478⟩,⟨Z3300,Z7550,Z3300,Z3300⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3352,Z7597,(R u65 Z21 65)⟩,⟨(R u84 Z1035 84),Z4330,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1773,(R Z5222 u79 79),Z1773,Z1773⟩,⟨(R u113 Z2516 113),(R (R Z6546 u34 34) u98 98),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3649,Z7724,(R u65 Z232 65)⟩,⟨Z1205,Z4599,Z1205,Z1205⟩,⟨(R Z1972 u98 98),Z5667,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨Z2746,Z6768,Z2746,Z2746⟩⟩,⟨⟨Z525,Z3879,Z7818,Z525⟩,⟨Z1385,(R (R Z4803 u8 8) u72 72),Z1385,Z1385⟩,⟨Z2199,Z6082,Z2199,Z2199⟩,⟨Z2868,Z7011,Z2868,Z2868⟩⟩,⟨⟨Z722,Z4099,Z722,Z722⟩,⟨Z1500,Z4910,Z1500,Z1500⟩,⟨(R u109 Z2323 109),Z6366,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u60 Z3068 60),Z7340,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3489,(R (R Z7643 u34 34) u98 98),(R u1 Z38 1)⟩,⟨Z1091,Z4382,Z1091,Z1091⟩,⟨Z1824,Z5421,Z1824,Z1824⟩,⟨(R u113 Z2555 113),Z6578,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3724,(R (R Z7743 u34 34) u98 98),(R Z296 u72 72)⟩,⟨(R u84 Z1245 84),Z4716,(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨(R u103 Z2021 103),Z5813,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2776,(R (R Z6829 u34 34) u98 98),Z2776,Z2776⟩⟩,⟨⟨(R Z563 u79 79),(R (R (R Z3984 u8 8) u72 72) u79 79),(R Z7845 u64 64),(R Z563 u79 79)⟩,⟨Z1411,(R (R Z4825 u8 8) u72 72),Z1411,Z1411⟩,⟨Z2236,Z6134,Z2236,Z2236⟩,⟨Z2885,(R (R Z7108 u34 34) u98 98),Z2885,Z2885⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4142,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1532 93),Z4979,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 (R u106 Z2360 106) 109),(R (R Z6412 u34 34) u98 98),(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨(R Z3180 u64 64),Z7364,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3534,Z7670,(R u1 Z102 1)⟩,⟨Z1139,Z4462,Z1139,Z1139⟩,⟨Z1861,Z5471,Z1861,Z1861⟩,⟨(R u113 Z2605 113),Z6636,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3795,(R (R Z7760 u34 34) u98 98),(R u65 Z441 65)⟩,⟨Z1316,(R (R Z4747 u8 8) u72 72),Z1316,Z1316⟩,⟨(R u103 Z2057 103),(R (R Z5990 u34 34) u98 98),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R Z2810 u39 39),Z6849,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z579,(R (R Z4016 u8 8) u72 72),Z579,Z579⟩,⟨Z1442,(R (R Z4847 u8 8) u72 72),Z1442,Z1442⟩,⟨(R u106 Z2269 106),Z6190,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u106 Z2982 106),Z7152,(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨Z936,(R Z4196 u79 79),Z936,Z936⟩,⟨(R u93 Z1580 93),Z5046,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2420 109),(R (R Z6456 u34 34) u98 98),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3242,Z7517,Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z3585,(R (R Z7693 u34 34) u98 98),(R (R Z164 u8 8) u20 20)⟩,⟨Z1172,Z4519,Z1172,Z1172⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5587,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2666,Z6696,Z2666,Z2666⟩⟩,⟨⟨Z496,Z3854,Z7782,Z496⟩,⟨Z1355,(R (R (R Z4769 u8 8) u72 72) u79 79),Z1355,Z1355⟩,⟨(R u109 Z2128 109),(R Z6026 u64 64),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2840,Z6914,Z2840,Z2840⟩⟩,⟨⟨(R Z614 u80 80),(R (R Z4047 u8 8) u72 72),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1484 93),(R (R Z4871 u8 8) u72 72),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2303 45),(R (R Z6256 u34 34) u98 98),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3043,(R (R Z7250 u34 34) u98 98),Z3043,Z3043⟩⟩,⟨⟨(R u84 Z1019 84),(R Z4239 u79 79),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1645,Z5128,Z1645,Z1645⟩,⟨(R Z2485 u80 80),Z6500,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3310,Z7567,Z3310,Z3310⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3373,Z7614,(R u65 Z25 65)⟩,⟨(R u84 Z1039 84),Z4347,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R Z1788 u39 39),(R Z5234 u79 79),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2521 113),(R (R Z6554 u34 34) u98 98),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z255,Z3658,(R Z7731 u64 64),Z255⟩,⟨(R (R Z1224 u8 8) u20 20),Z4614,(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨(R u103 Z2004 103),Z5700,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2754,Z6772,Z2754,Z2754⟩⟩,⟨⟨Z536,Z3883,(R Z7822 u64 64),Z536⟩,⟨Z1393,(R (R Z4809 u8 8) u72 72),Z1393,Z1393⟩,⟨Z2212,Z6090,Z2212,Z2212⟩,⟨Z2872,Z7028,Z2872,Z2872⟩⟩,⟨⟨(R u16 Z780 16),Z4114,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u29 Z1504 29),(R Z4922 u79 79),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2328 109),Z6382,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R (R u60 Z3075 60) u64 64),Z7346,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3496,(R (R Z7649 u34 34) u98 98),(R u65 Z63 65)⟩,⟨Z1107,Z4406,Z1107,Z1107⟩,⟨Z1828,Z5434,Z1828,Z1828⟩,⟨(R u49 Z2576 49),Z6588,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z300,Z3738,(R (R (R Z7747 u34 34) u64 64) u98 98),Z300⟩,⟨(R u29 Z1267 29),Z4731,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u103 Z2025 103),Z5907,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2780,Z6833,Z2780,Z2780⟩⟩,⟨⟨Z567,(R (R Z3996 u8 8) u72 72),(R Z7852 u64 64),Z567⟩,⟨Z1416,(R (R Z4829 u8 8) u72 72),Z1416,Z1416⟩,⟨Z2240,Z6146,Z2240,Z2240⟩,⟨Z2891,(R Z7117 u64 64),Z2891,Z2891⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4155,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1536 93),Z4997,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2364 109),Z6420,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3195,Z7377,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3546,(R Z7677 u64 64),(R u65 Z116 65)⟩,⟨Z1144,Z4472,Z1144,Z1144⟩,⟨(R Z1865 u98 98),Z5505,(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨(R u113 Z2615 113),Z6646,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z459,Z3803,(R (R (R Z7765 u34 34) u64 64) u98 98),Z459⟩,⟨Z1325,(R (R Z4753 u8 8) u72 72),Z1325,Z1325⟩,⟨(R u103 Z2062 103),Z5998,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2820,Z6856,Z2820,Z2820⟩⟩,⟨⟨(R u16 Z583 16),(R (R Z4030 u8 8) u72 72),(R u16 Z583 16),(R u16 Z583 16)⟩,⟨(R u84 Z1450 84),(R (R Z4853 u8 8) u72 72),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2275,Z6212,Z2275,Z2275⟩,⟨(R Z2994 u124 124),Z7181,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R Z959 u20 20),(R Z4203 u79 79),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u93 Z1592 93),(R Z5064 u79 79),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u16 Z2453 16),Z6466,(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨Z3260,(R (R Z7524 u34 34) u98 98),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u84 Z175 84),Z3594,Z7697,(R u84 Z175 84)⟩,⟨Z1190,Z4539,Z1190,Z1190⟩,⟨(R Z1945 u34 34),Z5603,(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨(R Z2675 u124 124),(R Z6712 u64 64),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u106 Z500 106),Z3861,(R Z7796 u64 64),(R u106 Z500 106)⟩,⟨Z1359,(R (R (R Z4773 u8 8) u72 72) u79 79),Z1359,Z1359⟩,⟨(R u106 Z2174 106),Z6046,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨Z2846,Z6960,Z2846,Z2846⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4052,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1488 93),(R (R Z4889 u8 8) u72 72),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2310 45),Z6266,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R Z3048 u124 124),Z7268,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R u84 Z1023 84),(R Z4248 u79 79),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1654,Z5144,Z1654,Z1654⟩,⟨(R u49 Z2497 49),Z6520,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨(R Z3315 u124 124),Z7576,(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3417,Z7630,(R u65 Z29 65)⟩,⟨(R u29 Z1044 29),Z4362,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u103 Z1798 103),(R Z5246 u79 79),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2526 49),(R (R Z6562 u34 34) u98 98),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z282,Z3675,(R (R Z7735 u34 34) u98 98),Z282⟩,⟨Z1229,Z4676,Z1229,Z1229⟩,⟨(R u103 Z2009 103),Z5748,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2768,Z6807,Z2768,Z2768⟩⟩,⟨⟨Z547,(R (R Z3974 u8 8) u72 72),Z7828,Z547⟩,⟨Z1401,(R (R Z4814 u8 8) u72 72),Z1401,Z1401⟩,⟨Z2220,Z6108,Z2220,Z2220⟩,⟨Z2876,Z7057,Z2876,Z2876⟩⟩,⟨⟨(R u16 Z787 16),Z4119,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u29 Z1508 29),Z4952,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2333 45),Z6390,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7353 u34 34) u98 98),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3503,Z7653,(R u65 Z69 65)⟩,⟨Z1117,Z4428,Z1117,Z1117⟩,⟨Z1838,Z5454,Z1838,Z1838⟩,⟨(R u49 Z2587 49),(R Z6598 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z3759,(R (R Z7751 u34 34) u98 98),(R (R Z325 u8 8) u39 39)⟩,⟨(R u93 Z1292 93),(R (R Z4737 u8 8) u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u103 Z2029 103),Z5966,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2784,(R (R Z6841 u34 34) u98 98),Z2784,Z2784⟩⟩,⟨⟨(R u16 Z571 16),(R (R Z4006 u8 8) u72 72),(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u60 Z1423 60),(R (R Z4836 u8 8) u72 72),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u60 Z2248 60),Z6158,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u113 Z2927 113),(R (R Z7130 u34 34) u98 98),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z906 u20 20),Z4176,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u29 Z1556 29),Z5010,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2386 45),Z6428,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3208,Z7386,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3564,Z7683,(R u65 Z126 65)⟩,⟨Z1149,Z4494,Z1149,Z1149⟩,⟨Z1869,Z5526,Z1869,Z1869⟩,⟨Z2628,Z6660,Z2628,Z2628⟩⟩,⟨⟨(R Z483 u42 42),Z3825,Z7770,(R Z483 u42 42)⟩,⟨Z1336,(R (R Z4757 u8 8) u72 72),Z1336,Z1336⟩,⟨Z2070,Z6006,Z2070,Z2070⟩,⟨(R u103 Z2827 103),(R Z6862 u64 64),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z595,(R (R Z4034 u8 8) u72 72),Z595,Z595⟩,⟨(R Z1462 u124 124),(R (R Z4858 u8 8) u72 72),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u106 Z2283 106),Z6238,(R u106 Z2283 106),(R u106 Z2283 106)⟩,⟨(R u60 Z3005 60),(R (R Z7228 u34 34) u98 98),(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨(R u84 Z969 84),(R Z4211 u79 79),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u16 Z1612 16),Z5092,(R u16 Z1612 16),(R u16 Z1612 16)⟩,⟨Z2469,Z6476,Z2469,Z2469⟩,⟨Z3293,(R (R (R Z7530 u34 34) u64 64) u98 98),Z3293,Z3293⟩⟩⟩,⟨⟨⟨Z182,Z3614,Z7712,Z182⟩,⟨Z1195,Z4555,Z1195,Z1195⟩,⟨(R Z1950 u34 34),Z5621,(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨(R u113 Z2713 113),(R (R Z6738 u34 34) u98 98),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u106 Z504 106),Z3866,Z7800,(R u106 Z504 106)⟩,⟨Z1369,(R (R (R Z4779 u8 8) u72 72) u79 79),Z1369,Z1369⟩,⟨(R u106 (R Z2184 u98 98) 106),Z6058,(R u106 (R Z2184 u98 98) 106),(R u106 (R Z2184 u98 98) 106)⟩,⟨Z2856,Z6975,Z2856,Z2856⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4062,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1492 93),(R (R Z4894 u8 8) u72 72),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2315 109),Z6280,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u60 Z3054 60),Z7320,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u84 Z1027 84),Z4314,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R Z1658 u80 80),Z5153,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u113 Z2508 113),(R Z6530 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3319,(R (R Z7588 u34 34) u98 98),Z3319,Z3319⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35575 ok35575)
