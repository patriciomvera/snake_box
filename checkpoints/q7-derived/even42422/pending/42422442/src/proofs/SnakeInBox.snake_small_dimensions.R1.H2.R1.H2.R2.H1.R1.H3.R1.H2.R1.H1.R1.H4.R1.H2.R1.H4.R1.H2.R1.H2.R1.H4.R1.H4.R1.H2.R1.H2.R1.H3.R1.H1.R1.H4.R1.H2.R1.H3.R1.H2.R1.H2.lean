import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1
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
private def s31091 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 131952335372318) (lf 1107967979624464406) (lf 57349)) (node (lf 8486285992611741450374) (lf 9298167905236374257692) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 44535523156041) (lf 900819986267308086) (lf 44535523156041) (lf 44535523156041)) (node (lf 139104664461525) (lf 138003205521456) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1122313) (lf 954862082686738484) (lf 9002902911963730853926) (lf 1122313)) (node (lf 12282405043) (lf 7084324435803647606824) (lf 12282405043) (lf 12282405043)) (node (lf 123709622509781) (lf 1135019264605536332) (lf 123709622509781) (lf 123709622509781)) (node (lf 17249067233) (lf 1130537662861443182) (lf 17249067233) (lf 17249067233))) (node (node (lf 12013723795) (lf 131955086876748) (lf 1071975465952673872) (lf 12013723795)) (node (lf 2056347) (lf 7527055302971760164908) (lf 2056347) (lf 2056347)) (node (lf 1990819) (lf 698136016963354636) (lf 1990819) (lf 1990819)) (node (lf 3506479) (lf 6051171644292049518604) (lf 3506479) (lf 3506479))) (node (node (lf 157232243326990) (lf 7822194192156302082076) (lf 157232243326990) (lf 157232243326990)) (node (lf 125907840311429) (lf 9371864819434403758126) (lf 125907840311429) (lf 125907840311429)) (node (lf 139104127639757) (lf 1130537656821645332) (lf 139104127639757) (lf 139104127639757)) (node (lf 3219847) (lf 7969876223440722624526) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1204363) (lf 107213658636328) (lf 7305658340891777351716) (lf 1204363)) (node (lf 11342766217) (lf 7084324430306089467934) (lf 11342766217) (lf 11342766217)) (node (lf 5973385285) (lf 8265105215404137693238) (lf 5973385285) (lf 5973385285)) (node (lf 16577781943) (lf 1130522266879852612) (lf 16577781943) (lf 16577781943))) (node (node (lf 7453250302387237781643) (lf 900827140072210486) (lf 972886377069330480) (lf 7453250302387237781643)) (node (lf 846776247694688404) (lf 7084360464600666636328) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1728667) (lf 1135024762163740750) (lf 1728667) (lf 1728667)) (node (lf 3195139) (lf 6051207670890045292552) (lf 3195139) (lf 3195139))) (node (node (lf 117110136283269) (lf 138551552344142) (lf 117110136283269) (lf 117110136283269)) (node (lf 12684992669) (lf 7822284272944942678060) (lf 12684992669) (lf 12684992669)) (node (lf 16443547845) (lf 1062934733606715404) (lf 16443547845) (lf 16443547845)) (node (lf 3178821) (lf 9076536751577721241612) (lf 3178821) (lf 3178821))) (node (node (lf 1843357) (lf 7084360458003596869660) (lf 1843357) (lf 1843357)) (node (lf 963880284776317062) (lf 7527091336166825705524) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 9298240007368015970476) (lf 1130522263792844822) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 810737553593761820) (lf 1153003977911222292) (lf 810737553593761820) (lf 810737553593761820)))) (node (node (node (lf 9463472261) (lf 864785690951942188) (lf 7969876235535350530084) (lf 9463472261)) (node (lf 90673421238059478307651620) (lf 7379517371482252951582) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1098995421161226388) (lf 1008911876090347584) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 17248985305) (lf 1071965573368102982) (lf 17248985305) (lf 17248985305))) (node (node (lf 13758472325) (lf 954868685058244672) (lf 8707755023276515573828) (lf 13758472325)) (node (lf 855784546461073558) (lf 864783492666884136) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 15101321375) (lf 1144046261780856928) (lf 15101321375) (lf 15101321375)) (node (lf 3244301) (lf 747672308155727880) (lf 3244301) (lf 3244301))) (node (node (lf 118209782145171) (lf 131956429316192) (lf 118209782145171) (lf 118209782145171)) (node (lf 12953575583) (lf 1080980470344876076) (lf 12953575583) (lf 12953575583)) (node (lf 16040911015) (lf 85221681004558) (lf 16040911015) (lf 16040911015)) (node (lf 3244369) (lf 1062926485121794060) (lf 3244369) (lf 3244369))) (node (node (lf 88255274414891845003001860) (lf 7379562406379015110684) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 119310502125765) (lf 9298059832039456702516) (lf 119310502125765) (lf 119310502125765)) (node (lf 1144046262788374758) (lf 1130533259848810532) (lf 1144046262788374758) (lf 1144046262788374758)) (node (lf 954852741669879836) (lf 140747420860436) (lf 954852741669879836) (lf 954852741669879836)))) (node (node (node (lf 2617368583) (lf 900827139535339566) (lf 9076770951952484466724) (lf 2617368583)) (node (lf 131403384971431) (lf 7896125284738862252062) (lf 131403384971431) (lf 131403384971431)) (node (lf 135804116066455) (lf 9372081002112122585152) (lf 135804116066455) (lf 135804116066455)) (node (lf 1139548161054703804) (lf 17181925456) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 9961593105864873598982) (lf 954873085252239432) (lf 9076861041537218084932) (lf 9961593105864873598982)) (node (lf 1405158271735988264) (lf 9298077839840896450600) (lf 1405158271735988264) (lf 1405158271735988264)) (node (lf 942183) (lf 891797947497889800) (lf 942183) (lf 942183)) (node (lf 3522847) (lf 1153029265873731592) (lf 3522847) (lf 3522847))) (node (node (lf 729111) (lf 9297870667660967264284) (lf 729111) (lf 729111)) (node (lf 1614019) (lf 7896026214343152943150) (lf 1614019) (lf 1614019)) (node (lf 1646761) (lf 738675560972320788) (lf 1646761) (lf 1646761)) (node (lf 3342701) (lf 7231862345302922264590) (lf 3342701) (lf 3342701))) (node (node (lf 88858040197222780681601030) (lf 8265060165114212745244) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 59928820162573) (lf 1080981570393391156) (lf 59928820162573) (lf 59928820162573)) (node (lf 9224480056519836713138) (lf 1130522264866586662) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 1144000075715338268) (lf 6125057705276382412822) (lf 1144000075715338268) (lf 1144000075715338268))))) (node (node (node (node (lf 155659) (lf 774711505823563816) (lf 1153029266813255702) (lf 155659)) (node (lf 26940786663461) (lf 9372080982320913285148) (lf 26940786663461) (lf 26940786663461)) (node (lf 12396644407632502292552) (lf 9298059833138968330294) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 2023543) (lf 138004682096688) (lf 2023543) (lf 2023543))) (node (node (lf 9740205152082650513412) (lf 1008913530995081268) (lf 140748629082150) (lf 9740205152082650513412)) (node (lf 16308953267) (lf 7822194198753371848744) (lf 16308953267) (lf 16308953267)) (node (lf 15101272279) (lf 9298113888429124780108) (lf 15101272279) (lf 15101272279)) (node (lf 17249050865) (lf 140754334679156) (lf 17249050865) (lf 17249050865))) (node (node (lf 1946329107) (lf 1135019264605519939) (lf 1108015258624950352) (lf 1946329107)) (node (lf 8389140541) (lf 6715425585324827770924) (lf 8389140541) (lf 8389140541)) (node (lf 7315693637) (lf 738675560435449868) (lf 7315693637) (lf 7315693637)) (node (lf 3309873) (lf 7969660049559096819724) (lf 3309873) (lf 3309873))) (node (node (lf 10671546511) (lf 9297933718055750565916) (lf 10671546511) (lf 10671546511)) (node (lf 8412670170696942895236) (lf 1135002771931119662) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 132507057823949) (lf 738675561106538518) (lf 132507057823949) (lf 132507057823949)) (node (lf 3383707) (lf 972855590743834638) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1597587) (lf 1008898686447255592) (lf 9002758795676143108132) (lf 1597587)) (node (lf 11745468587) (lf 7084333437505344225310) (lf 11745468587) (lf 11745468587)) (node (lf 64327135043605) (lf 8265042170506912530496) (lf 64327135043605) (lf 64327135043605)) (node (lf 135805995245751) (lf 1130534361507938372) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 42334217805837) (lf 1008906383028650038) (lf 129749620490288) (lf 42334217805837)) (node (lf 9002857884217955877012) (lf 7896017203845363302440) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 794709) (lf 139654083887182) (lf 794709) (lf 794709)) (node (lf 3318163) (lf 7305586267904576503816) (lf 3318163) (lf 3318163))) (node (node (lf 954862087049461892) (lf 131955623100483) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1564735) (lf 900814488709169196) (lf 1564735) (lf 1564735)) (node (lf 7986864231) (lf 1098963530625744908) (lf 7986864231) (lf 7986864231)) (node (lf 3293509) (lf 972854491231944716) (lf 3293509) (lf 3293509))) (node (node (lf 1335331) (lf 7822230220953321111580) (lf 1335331) (lf 1335331)) (node (lf 1646665) (lf 1080963978207084596) (lf 1646665) (lf 1646665)) (node (lf 69826438291503) (lf 1130538756467507222) (lf 69826438291503) (lf 69826438291503)) (node (lf 878301993364799516) (lf 7305649324896429572116) (lf 878301993364799516) (lf 878301993364799516)))) (node (node (node (lf 10000375941) (lf 94568939372588) (lf 7969885242734605287460) (lf 10000375941)) (node (lf 846771849111306380) (lf 8264961087021922041886) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 48934106488855) (lf 8265096213702441074752) (lf 48934106488855) (lf 48934106488855)) (node (lf 2072827) (lf 1130538759688732742) (lf 2072827) (lf 2072827))) (node (node (lf 95118293049477) (lf 1008913531800387648) (lf 1153030369411907652) (lf 95118293049477)) (node (lf 1107989974220062870) (lf 7527172394363048755240) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1144037465621446814) (lf 698136016694919176) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3211535) (lf 8707610875103090622472) (lf 3211535) (lf 3211535))) (node (node (lf 118209782145159) (lf 138554572562556) (lf 118209782145159) (lf 118209782145159)) (node (lf 17114325175) (lf 9298122878036193493036) (lf 17114325175) (lf 17114325175)) (node (lf 1974503) (lf 891797947900542990) (lf 1974503) (lf 1974503)) (node (lf 3490135) (lf 9076861010750892507148) (lf 3490135) (lf 3490135))) (node (node (lf 99517145063557) (lf 7896071240443822080028) (lf 99517145063557) (lf 99517145063557)) (node (lf 13490512009) (lf 1080976072835170356) (lf 13490512009) (lf 13490512009)) (node (lf 1144046262788341934) (lf 1130538757407031332) (lf 1144046262788341934) (lf 1144046262788341934)) (node (lf 963856087936163868) (lf 1153029266679037972) (lf 963856087936163868) (lf 963856087936163868)))) (node (node (node (lf 4765048839) (lf 107214061289518) (lf 1153055656032239652) (lf 4765048839)) (node (lf 1071952929991475342) (lf 131951999172638) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 9076770979996205891734) (lf 963880277192065096) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1720444884563640382) (lf 1130534362850115672) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 96217938911367) (lf 1135017068199903304) (lf 1071965570347958342) (lf 96217938911367)) (node (lf 1548459) (lf 1080980470076440616) (lf 1548459) (lf 1548459)) (node (lf 1892581) (lf 972862740790706184) (lf 1892581) (lf 1892581)) (node (lf 3260709) (lf 1153030365385375752) (lf 3260709) (lf 3260709))) (node (node (lf 729097) (lf 7379454319987958022172) (lf 729097) (lf 729097)) (node (lf 1613893) (lf 864786791201767470) (lf 1613893) (lf 1613893)) (node (lf 16040960235) (lf 85222083657748) (lf 16040960235) (lf 16040960235)) (node (lf 3309935) (lf 8781388847497343172622) (lf 3309935) (lf 3309935))) (node (node (lf 88859811120685952352403462) (lf 954848888547295260) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 130305886822541) (lf 9371954894725486215220) (lf 130305886822541) (lf 130305886822541)) (node (lf 13724904574675183108148) (lf 1130534359494672422) (lf 13724904574675183108148) (lf 13724904574675183108148)) (node (lf 810737553727979550) (lf 738672807629848598) (lf 810737553727979550) (lf 810737553727979550))))) (node (node (node (node (lf 1138821) (lf 810740302842593320) (lf 972859988790345750) (lf 1138821)) (node (lf 26940786663433) (lf 6715371534432717832222) (lf 26940786663433) (lf 26940786663433)) (node (lf 14430150867) (lf 8265060179407863906358) (lf 14430150867) (lf 14430150867)) (node (lf 13798732086115580952630) (lf 138005219033136) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 13490004101) (lf 1135006073083625524) (lf 9076861025044543668262) (lf 13490004101)) (node (lf 3557072917) (lf 7379481348182792060968) (lf 3557072917) (lf 3557072917)) (node (lf 15101272265) (lf 1080987069562224716) (lf 15101272265) (lf 15101272265)) (node (lf 141304224686273) (lf 5534689829625983565832) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 5704687637) (lf 1144026468625399884) (lf 140753863868496) (lf 5704687637)) (node (lf 8389107741) (lf 7896017206044386557996) (lf 8389107741) (lf 8389107741)) (node (lf 6778560549) (lf 85221546786828) (lf 6778560549) (lf 6778560549)) (node (lf 3359035) (lf 1153003977374351372) (lf 3359035) (lf 3359035))) (node (node (lf 8191210140077751713934) (lf 7379481341585722294300) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 98530627489893313900199942) (lf 1080981569990737966) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 132507057627309) (lf 137998776008726) (lf 132507057627309) (lf 132507057627309)) (node (lf 734173611149213724) (lf 9076861011850404134926) (lf 734173611149213724) (lf 734173611149213724)))) (node (node (node (lf 1409359877) (lf 1134999476013858856) (lf 90165322580004) (lf 1409359877)) (node (lf 15772016811) (lf 1080959578684112926) (lf 15772016811) (lf 15772016811)) (node (lf 134704470319253) (lf 7822338327135587500096) (lf 134704470319253) (lf 134704470319253)) (node (lf 135805189939383) (lf 140750642962500) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 9887797121271134789636) (lf 1135007172595253302) (lf 1071975465952673840) (lf 9887797121271134789636)) (node (lf 3691307031) (lf 7084369471799921393704) (lf 3691307031) (lf 3691307031)) (node (lf 696397) (lf 1135039061720793172) (lf 696397) (lf 696397)) (node (lf 3547567) (lf 6125057697579801018376) (lf 3547567) (lf 3547567))) (node (node (lf 3691175955) (lf 1144030862041055299) (lf 3691175955) (lf 3691175955)) (node (lf 4228309039) (lf 918828887218683948) (lf 4228309039) (lf 4228309039)) (node (lf 7986798631) (lf 140754333827084) (lf 7986798631) (lf 7986798631)) (node (lf 3227975) (lf 882782498147827724) (lf 3227975) (lf 3227975))) (node (node (lf 1368227) (lf 9297969746852769595420) (lf 1368227) (lf 1368227)) (node (lf 48933703852103) (lf 7822284277342989189172) (lf 48933703852103) (lf 48933703852103)) (node (lf 13503584176538181550126) (lf 137999715532836) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 900809546141335580) (lf 1153011674492731412) (lf 900809546141335580) (lf 900809546141335580)))) (node (node (node (lf 13221666949) (lf 1008900885470511148) (lf 9076689887159191650340) (lf 13221666949)) (node (lf 1062952877763625100) (lf 7896071241543333707806) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1540295949653041174) (lf 1080981571198697536) (lf 1540295949653041174) (lf 1540295949653041174)) (node (lf 2072701) (lf 138003205521488) (lf 2072701) (lf 2072701))) (node (node (lf 7527046286980775231620) (lf 1135012670153392192) (lf 1098986069003206724) (lf 7527046286980775231620)) (node (lf 450613) (lf 8265042157312772997160) (lf 450613) (lf 450613)) (node (lf 17248821471) (lf 738675560167014408) (lf 17248821471) (lf 17248821471)) (node (lf 3424537) (lf 891787497708060680) (lf 3424537) (lf 3424537))) (node (node (lf 963870385950048390) (lf 139654083887171) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1581121) (lf 7527082325669036064814) (lf 1581121) (lf 1581121)) (node (lf 1892521) (lf 972862741193359374) (lf 1892521) (lf 1892521)) (node (lf 3473761) (lf 6051207674188580175886) (lf 3473761) (lf 3473761))) (node (node (lf 125906229436549) (lf 9371810766343270563868) (lf 125906229436549) (lf 125906229436549)) (node (lf 14564270217) (lf 131953475567668) (lf 14564270217) (lf 14564270217)) (node (lf 17248952559) (lf 137999849750566) (lf 17248952559) (lf 17248952559)) (node (lf 1008913529384468508) (lf 972858889278717972) (lf 1008913529384468508) (lf 1008913529384468508)))) (node (node (node (lf 13355786375) (lf 131953073610798) (lf 1107976775717486630) (lf 13355786375)) (node (lf 35737416622125) (lf 8265105202209998159902) (lf 35737416622125) (lf 35737416622125)) (node (lf 48934106603593) (lf 8265096218100487585864) (lf 48934106603593) (lf 48934106603593)) (node (lf 9445881521099733975230) (lf 1130534364192292972) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1171593) (lf 1144024269602144328) (lf 8707836089169320017990) (lf 1171593)) (node (lf 1564843) (lf 9298122875837170237480) (lf 1564843) (lf 1564843)) (node (lf 1925351) (lf 1071941932593037320) (lf 1925351) (lf 1925351)) (node (lf 3211559) (lf 140746615816200) (lf 3211559) (lf 3211559))) (node (node (lf 1269907) (lf 8264898035527627112476) (lf 1269907) (lf 1269907)) (node (lf 97926681115941660810297348) (lf 9298023799943902789678) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9224444023324234301610) (lf 137998642053140) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3277173) (lf 747675608838094862) (lf 3277173) (lf 3277173))) (node (node (lf 100616656707719) (lf 7896161312436369653788) (lf 100616656707719) (lf 100616656707719)) (node (lf 1062962225558880396) (lf 7379562420672666271798) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 139104664576213) (lf 140754334040102) (lf 139104664576213) (lf 139104664576213)) (node (lf 864777994370547742) (lf 747680004737122326) (lf 864777994370547742) (lf 864777994370547742))))) (node (node (node (node (lf 1138823) (lf 900827139132686376) (lf 9076861016248450646038) (lf 1138823)) (node (lf 2751766537) (lf 7895963155152276619294) (lf 2751766537) (lf 2751766537)) (node (lf 14430134419) (lf 131953609785398) (lf 14430134419) (lf 14430134419)) (node (lf 17114783975) (lf 1130512371275055172) (lf 17114783975) (lf 17114783975))) (node (node (lf 2885804043) (lf 1144013269854871604) (lf 972885277557686320) (lf 2885804043)) (node (lf 99517816152213) (lf 8264925063722461151272) (lf 99517816152213) (lf 99517816152213)) (node (lf 2056415) (lf 963886874261880910) (lf 2056415) (lf 2056415)) (node (lf 17248821441) (lf 7305577260705321746440) (lf 17248821441) (lf 17248821441))) (node (node (lf 117110136283283) (lf 16107462734) (lf 1153055659521900632) (lf 117110136283283)) (node (lf 16980123837) (lf 7084369473998944649260) (lf 16980123837) (lf 16980123837)) (node (lf 1876133) (lf 891797947766325260) (lf 1876133) (lf 1876133)) (node (lf 3408193) (lf 7305649320498383061004) (lf 3408193) (lf 3408193))) (node (node (lf 1581215) (lf 7895990175650529263644) (lf 1581215) (lf 1581215)) (node (lf 127008023060679) (lf 9371954891426951331886) (lf 127008023060679) (lf 127008023060679)) (node (lf 139104127393965) (lf 1130512368188047382) (lf 139104127393965) (lf 139104127393965)) (node (lf 774708756574732316) (lf 7231799298206673846292) (lf 774708756574732316) (lf 774708756574732316)))) (node (node (node (lf 2483134469) (lf 810742501865848876) (lf 1107975676205858852) (lf 2483134469)) (node (lf 26941055082509) (lf 8264952079822667284510) (lf 26941055082509) (lf 26941055082509)) (node (lf 134704470204565) (lf 9298077853035035983936) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577896665) (lf 972886381565771846) (lf 16577896665) (lf 16577896665))) (node (node (lf 95118293049483) (lf 900825483422752832) (lf 140753461166128) (lf 95118293049483)) (node (lf 65424633159703) (lf 8264961092519480180776) (lf 65424633159703) (lf 65424633159703)) (node (lf 630813) (lf 1135039061855010902) (lf 630813) (lf 630813)) (node (lf 3293449) (lf 7969732104954111623176) (lf 3293449) (lf 3293449))) (node (node (lf 30238650327059) (lf 1135024762163740739) (lf 30238650327059) (lf 30238650327059)) (node (lf 8523341871) (lf 9371864818334892130348) (lf 8523341871) (lf 8523341871)) (node (lf 1892551) (lf 738675560569667598) (lf 1892551) (lf 1892551)) (node (lf 3359055) (lf 7969885229540465754124) (lf 3359055) (lf 3359055))) (node (node (lf 29140078370853) (lf 7527091322972686172188) (lf 29140078370853) (lf 29140078370853)) (node (lf 44535120437257) (lf 900818886755680308) (lf 44535120437257) (lf 44535120437257)) (node (lf 132507192058031) (lf 1130512369127571492) (lf 132507192058031) (lf 132507192058031)) (node (lf 918820090991370268) (lf 891794094777827348) (lf 918820090991370268) (lf 918820090991370268)))) (node (node (node (lf 1543577607) (lf 810743601377476654) (lf 1107975676206120996) (lf 1543577607)) (node (lf 61026184060943) (lf 9371810767442782191646) (lf 61026184060943) (lf 61026184060943)) (node (lf 135804250415303) (lf 9298167925027583557696) (lf 135804250415303) (lf 135804250415303)) (node (lf 1153060609606975724) (lf 138004682096720) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 9961448981879698046982) (lf 918844280247222339) (lf 8781623064364780814404) (lf 9961448981879698046982)) (node (lf 4362510377) (lf 918826688195428392) (lf 4362510377) (lf 4362510377)) (node (lf 876645) (lf 85221278351368) (lf 876645) (lf 876645)) (node (lf 3408159) (lf 7305793433487435923464) (lf 3408159) (lf 3408159))) (node (node (lf 188437) (lf 7379409283991684235292) (lf 188437) (lf 188437)) (node (lf 17248559293) (lf 9297969756748374245422) (lf 17248559293) (lf 17248559293)) (node (lf 1876137) (lf 1130538755930636302) (lf 1876137) (lf 1876137)) (node (lf 3162467) (lf 8781325797102559870990) (lf 3162467) (lf 3162467))) (node (node (lf 8412526037914533249156) (lf 9371846795140289593372) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1053954476615417994) (lf 1080980470881746996) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7986913395) (lf 1130512369261789222) (lf 7986913395) (lf 7986913395)) (node (lf 1134996726765027356) (lf 140747421122580) (lf 1134996726765027356) (lf 1134996726765027356)))) (node (node (node (lf 11208417415) (lf 864790095440904244) (lf 7969876236634862157862) (lf 11208417415)) (node (lf 1369129474381430824) (lf 1144046257351671838) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 53332287332425) (lf 1135039060915486792) (lf 53332287332425) (lf 53332287332425)) (node (lf 141304359002353) (lf 1130538762238869612) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 1543675923) (lf 954875276826345539) (lf 1153051260267364422) (lf 1543675923)) (node (lf 1466523) (lf 9371954888128416448552) (lf 1466523) (lf 1466523)) (node (lf 1990891) (lf 1107970729612066824) (lf 1990891) (lf 1990891)) (node (lf 3326247) (lf 1153040260990173192) (lf 3326247) (lf 3326247))) (node (node (lf 10537312397) (lf 7084324429206577840156) (lf 10537312397) (lf 10537312397)) (node (lf 112713432342661) (lf 918829986730311726) (lf 112713432342661) (lf 112713432342661)) (node (lf 13429788191944845590572) (lf 1130533258775068692) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3277175) (lf 972855590743572494) (lf 3277175) (lf 3277175))) (node (node (lf 127005875364007) (lf 9371900838335818137628) (lf 127005875364007) (lf 127005875364007)) (node (lf 61028331806735) (lf 7896071254737473241142) (lf 61028331806735) (lf 61028331806735)) (node (lf 16980549813) (lf 138001997414448) (lf 16980549813) (lf 16980549813)) (node (lf 954849988058832926) (lf 8781397859094644441110) (lf 954849988058832926) (lf 954849988058832926)))))) (node (node (node (node (node (lf 90117) (lf 131951999082526) (lf 7305793441184017317910) (lf 90117)) (node (lf 8486322021408760414342) (lf 9371954881531346681884) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 53331750412365) (lf 7896107283534492270646) (lf 53331750412365) (lf 53331750412365)) (node (lf 139104664461493) (lf 129752774836272) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 4899020807) (lf 963869282075697204) (lf 1153030367398641702) (lf 4899020807)) (node (lf 12148170899) (lf 7379472340983537303592) (lf 12148170899) (lf 12148170899)) (node (lf 119311441764553) (lf 7896161338824648720460) (lf 119311441764553) (lf 119311441764553)) (node (lf 17249067201) (lf 1130538762373087342) (lf 17249067201) (lf 17249067201))) (node (node (lf 14161207443) (lf 131955086164035) (lf 1098997064119550032) (lf 14161207443)) (node (lf 9224227824150015983770) (lf 783720898397323308) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1597603) (lf 698139315498287116) (lf 1597603) (lf 1597603)) (node (lf 3178801) (lf 5534689831825006821388) (lf 3178801) (lf 3178801))) (node (node (lf 157234323775510) (lf 7895981168451274506268) (lf 157234323775510) (lf 157234323775510)) (node (lf 8412670172896167502018) (lf 954858784151945262) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 139104127639725) (lf 1130538756333289492) (lf 139104127639725) (lf 139104127639725)) (node (lf 3375485) (lf 891790796914212878) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1335435) (lf 954870334661230632) (lf 747687703466000420) (lf 1335435)) (node (lf 11342749833) (lf 7527046288075924013086) (lf 11342749833) (lf 11342749833)) (node (lf 64327403610181) (lf 1080987068085829686) (lf 64327403610181) (lf 64327403610181)) (node (lf 16577650871) (lf 1062957274601717828) (lf 16577650871) (lf 16577650871))) (node (node (lf 1155085) (lf 918834384642531382) (lf 1062958370958917680) (lf 1155085)) (node (lf 1098981675319574692) (lf 7379508369780556333096) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 2056395) (lf 131956428505166) (lf 2056395) (lf 2056395)) (node (lf 3219847) (lf 6124994647185017716744) (lf 3219847) (lf 3219847))) (node (node (lf 810733704834072708) (lf 963886874261880899) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 16980091053) (lf 1080969475228434476) (lf 16980091053) (lf 16980091053)) (node (lf 16443547813) (lf 1130533258238197772) (lf 16443547813) (lf 16443547813)) (node (lf 3195205) (lf 1153011673955860492) (lf 3195205) (lf 3195205))) (node (node (lf 15101075613) (lf 7379508363183486566428) (lf 15101075613) (lf 15101075613)) (node (lf 1035937878814244998) (lf 819754093462863924) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 9298226494919463764140) (lf 1062934734277804054) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 810733699330375708) (lf 6125057704176870785044) (lf 810733699330375708) (lf 810733699330375708)))) (node (node (node (lf 10000343173) (lf 900814494413422636) (lf 9076680879959936892964) (lf 10000343173)) (node (lf 90673421238057828838834188) (lf 7527091324072197799966) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1098997070629994644) (lf 131954280874048) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 2007257) (lf 1130534361642156102) (lf 2007257) (lf 2007257))) (node (node (lf 11611119757) (lf 954868679756505152) (lf 8781541999571487998020) (lf 11611119757)) (node (lf 1107989974220161190) (lf 8265006128515753967656) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 17114587351) (lf 9372081019704308629600) (lf 17114587351) (lf 17114587351)) (node (lf 3293453) (lf 7231871349203642138632) (lf 3293453) (lf 3293453))) (node (node (lf 100615985488007) (lf 1135030259721961539) (lf 100615985488007) (lf 100615985488007)) (node (lf 17114341567) (lf 9298113870836938735660) (lf 17114341567) (lf 17114341567)) (node (lf 16577781959) (lf 137998239137806) (lf 16577781959) (lf 16577781959)) (node (lf 3342673) (lf 140746884251660) (lf 3342673) (lf 3342673))) (node (node (lf 88255274414894044026257412) (lf 7527136358968959959068) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 13490512069) (lf 7822338320538517733428) (lf 13490512069) (lf 13490512069)) (node (lf 9372026984762366017710) (lf 1071946881670430756) (lf 9372026984762366017710) (lf 9372026984762366017710)) (node (lf 954848888547205148) (lf 7305793440084505690132) (lf 954848888547205148) (lf 954848888547205148)))) (node (node (node (lf 4764852231) (lf 918829992434565166) (lf 1153040262869221412) (lf 4764852231)) (node (lf 131403384938639) (lf 1080976071358775326) (lf 131403384938639) (lf 131403384938639)) (node (lf 9076798002144061571270) (lf 918844280381472840) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2089087) (lf 1062968269717995608) (lf 2089087) (lf 2089087))) (node (node (lf 11745222795) (lf 963880284506996808) (lf 1153051260133146692) (lf 11745222795)) (node (lf 1414164371881738282) (lf 963862685006020648) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 843843) (lf 1130512367248523272) (lf 843843) (lf 843843)) (node (lf 3178789) (lf 891787498379329544) (lf 3178789) (lf 3178789))) (node (node (lf 172041) (lf 6641584557038233780252) (lf 172041) (lf 172041)) (node (lf 1630403) (lf 8264961095818015064110) (lf 1630403) (lf 1630403)) (node (lf 1080990369708572840) (lf 1130493676355878932) (lf 1080990369708572840) (lf 1080990369708572840)) (node (lf 3162479) (lf 7305649321597894688782) (lf 3162479) (lf 3162479))) (node (node (lf 88859811120685952419553314) (lf 1080976071224557596) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 59928551661581) (lf 9298122882434240004148) (lf 59928551661581) (lf 59928551661581)) (node (lf 2007157) (lf 1062940781927301158) (lf 2007157) (lf 2007157)) (node (lf 1144021518205829148) (lf 738672805482364950) (lf 1144021518205829148) (lf 1144021518205829148))))) (node (node (node (node (lf 286731) (lf 878296496611885096) (lf 891795194960723990) (lf 286731)) (node (lf 2751782949) (lf 6346436652957855711262) (lf 2751782949) (lf 2751782949)) (node (lf 1513254010252525640) (lf 918834384776822838) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 69826975031351) (lf 134150821412912) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 11342520455) (lf 131953476263988) (lf 8781623047872106397734) (lf 11342520455)) (node (lf 16308920467) (lf 8264916056523206393896) (lf 16308920467) (lf 16308920467)) (node (lf 123709622493385) (lf 9371900864724097204300) (lf 123709622493385) (lf 123709622493385)) (node (lf 17249050849) (lf 140754334695542) (lf 17249050849) (lf 17249050849))) (node (node (lf 46731190509587) (lf 1135019269370642508) (lf 140753326932048) (lf 46731190509587)) (node (lf 4094074925) (lf 7379508371979579588652) (lf 4094074925) (lf 4094074925)) (node (lf 7315693605) (lf 1130493675819008012) (lf 7315693605) (lf 7315693605)) (node (lf 3195187) (lf 1153002877862707212) (lf 3195187) (lf 3195187))) (node (node (lf 12819095703) (lf 9371720694350722990108) (lf 12819095703) (lf 12819095703)) (node (lf 8412670172895966150788) (lf 1080980470479093806) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 132507057823917) (lf 747682760361295894) (lf 132507057823917) (lf 132507057823917)) (node (lf 3408255) (lf 1071934784022380558) (lf 3408255) (lf 3408255)))) (node (node (node (lf 7158066364012550996100) (lf 1008913530189774888) (lf 1153012775078117412) (lf 7158066364012550996100)) (node (lf 11611234443) (lf 7527055295275178770462) (lf 11611234443) (lf 11611234443)) (node (lf 12544308436063486509076) (lf 1080973874617188416) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 140204310323415) (lf 1130537660042870852) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 9887652997285959254020) (lf 1008913531129298998) (lf 130849266335792) (lf 9887652997285959254020)) (node (lf 1098981675319459988) (lf 8264952085320225423400) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 794701) (lf 9298122900026426048596) (lf 794701) (lf 794701)) (node (lf 3350935) (lf 675614716265152520) (lf 3350935) (lf 3350935))) (node (node (lf 954862087519248516) (lf 131955624009812) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 4362592303) (lf 7822320301741961707564) (lf 4362592303) (lf 4362592303)) (node (lf 7449927751) (lf 1130537656284774412) (lf 7449927751) (lf 7449927751)) (node (lf 3342661) (lf 1098955282677366796) (lf 3342661) (lf 3342661))) (node (node (lf 303139) (lf 7896017197248293535772) (lf 303139) (lf 303139)) (node (lf 44535120453701) (lf 9297978767246163886132) (lf 44535120453701) (lf 44535120453701)) (node (lf 69826438094895) (lf 140754333909014) (lf 69826438094895) (lf 69826438094895)) (node (lf 864780749122306076) (lf 738671708118220820) (lf 864780749122306076) (lf 864780749122306076)))) (node (node (node (lf 11074117765) (lf 107213927071788) (lf 8707755005684329529380) (lf 11074117765)) (node (lf 1062952877763674276) (lf 1080963976730689566) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 65426915254295) (lf 1080980471687053376) (lf 65426915254295) (lf 65426915254295)) (node (lf 2089211) (lf 140750777180230) (lf 2089211) (lf 2089211))) (node (node (lf 112710479093893) (lf 131954281570368) (lf 972885277557784644) (lf 112710479093893)) (node (lf 9076653868811560468630) (lf 900812289685913640) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1843297) (lf 698139315229851656) (lf 1843297) (lf 1843297)) (node (lf 3244303) (lf 9002758780282980319240) (lf 3244303) (lf 3244303))) (node (node (lf 819742003734659206) (lf 138554572243011) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12819226783) (lf 1080987067414741036) (lf 12819226783) (lf 12819226783)) (node (lf 16175128777) (lf 1130512367651176462) (lf 16175128777) (lf 16175128777)) (node (lf 3539287) (lf 6051198666989325418510) (lf 3539287) (lf 3539287))) (node (node (lf 125906229469349) (lf 8265006121918684200988) (lf 125906229469349) (lf 125906229469349)) (node (lf 14564270277) (lf 9298077846437966217268) (lf 14564270277) (lf 14564270277)) (node (lf 1144045712696983726) (lf 140748495478820) (lf 1144045712696983726) (lf 1144045712696983726)) (node (lf 963877533110681628) (lf 891794095449096212) (lf 963877533110681628) (lf 963877533110681628)))) (node (node (node (lf 9597689991) (lf 954858784151855150) (lf 91264834207782) (lf 9597689991)) (node (lf 1071961176664260750) (lf 8265096195010743402526) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 9076798002144061472918) (lf 1008916274136858696) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 141304358953199) (lf 1130537661385048152) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 783713206178758790) (lf 1135017065582231619) (lf 1098987168514834502) (lf 783713206178758790)) (node (lf 1548443) (lf 9298113868637915480104) (lf 1548443) (lf 1548443)) (node (lf 1925349) (lf 1130522262853320712) (lf 1925349) (lf 1925349)) (node (lf 3309861) (lf 972852292208951304) (lf 3309861) (lf 3309861))) (node (node (lf 1261056275651919880) (lf 7527028272577902870556) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 46734412161093) (lf 7896071250339426730030) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906726059) (lf 882790749048438804) (lf 15906726059) (lf 15906726059)) (node (lf 3342703) (lf 9002749776382260445198) (lf 3342703) (lf 3342703))) (node (node (lf 100617059377319) (lf 1008892084881047580) (lf 100617059377319) (lf 100617059377319)) (node (lf 129756131049668) (lf 1135039059573309492) (lf 129756131049668) (lf 129756131049668)) (node (lf 16980549875) (lf 1098969578946330662) (lf 16980549875) (lf 16980549875)) (node (lf 810734798842003486) (lf 7969732112650693017622) (lf 810734798842003486) (lf 810734798842003486))))) (node (node (node (node (lf 1204357) (lf 819747502097350696) (lf 140747555340310) (lf 1204357)) (node (lf 2751782921) (lf 7084306415907579953182) (lf 2751782921) (lf 2751782921)) (node (lf 16309199059) (lf 1080976072969388086) (lf 16309199059) (lf 16309199059)) (node (lf 17114783987) (lf 17181138992) (lf 17114783987) (lf 17114783987))) (node (node (lf 13490266249) (lf 1135006070465912884) (lf 1153052357631524902) (lf 13490266249)) (node (lf 7852171301) (lf 7527055300772736909352) (lf 7852171301) (lf 7852171301)) (node (lf 1008925627905638600) (lf 1135039061183922252) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 141304224555201) (lf 6051198663690790535176) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 46732801187861) (lf 116553870327875) (lf 9076861052532334362712) (lf 46732801187861)) (node (lf 12953559221) (lf 1080962878158569516) (lf 12953559221) (lf 12953559221)) (node (lf 1941733) (lf 137998104920076) (lf 1941733) (lf 1941733)) (node (lf 3391803) (lf 6125057699778824273932) (lf 3391803) (lf 3391803))) (node (node (lf 1302685) (lf 7527055294175667142684) (lf 1302685) (lf 1302685)) (node (lf 98531217785703672605851654) (lf 9298122879135705120814) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 139104127590605) (lf 882790749182656534) (lf 139104127590605) (lf 139104127590605)) (node (lf 711654507528044572) (lf 1153052356020912142) (lf 711654507528044572) (lf 711654507528044572)))) (node (node (node (lf 2483101701) (lf 1144006675268616232) (lf 972867685371478052) (lf 2483101701)) (node (lf 15771984011) (lf 6715425577628246376478) (lf 15771984011) (lf 15771984011)) (node (lf 134704738771141) (lf 7896125303430559924288) (lf 134704738771141) (lf 134704738771141)) (node (lf 9372058511608756486326) (lf 140754334285892) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 10537246859) (lf 1135014320695902262) (lf 140751984590896) (lf 10537246859)) (node (lf 7986405415) (lf 7379517376979811090472) (lf 7986405415) (lf 7986405415)) (node (lf 1024085) (lf 1144046260975550548) (lf 1024085) (lf 1024085)) (node (lf 3178761) (lf 738665108900970504) (lf 3178761) (lf 3178761))) (node (node (lf 3691241495) (lf 1008923970718318659) (lf 3691241495) (lf 3691241495)) (node (lf 4228309023) (lf 7822338316140471222316) (lf 4228309023) (lf 4228309023)) (node (lf 6912794663) (lf 698139315632504846) (lf 6912794663) (lf 6912794663)) (node (lf 3293511) (lf 7969876222341210996748) (lf 3293511) (lf 3293511))) (node (node (lf 1400995) (lf 9371756723147742019612) (lf 1400995) (lf 1400995)) (node (lf 44535120453641) (lf 8265006135112823734324) (lf 44535120453641) (lf 44535120453641)) (node (lf 140203907735787) (lf 882795697320525860) (lf 140203907735787) (lf 140203907735787)) (node (lf 900805692213452828) (lf 7231871355800711905300) (lf 900805692213452828) (lf 900805692213452828)))) (node (node (node (lf 13221798021) (lf 1008900880973979692) (lf 1153030367264423972) (lf 13221798021)) (node (lf 1433647) (lf 8265006123018195828766) (lf 1433647) (lf 1433647)) (node (lf 12618104419557713690646) (lf 9298122889031309770816) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 1711436585663037500) (lf 129752774836304) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 1171471) (lf 1135012667535679552) (lf 1107993268392165444) (lf 1171471)) (node (lf 4362526761) (lf 1080973873006575656) (lf 4362526761) (lf 4362526761)) (node (lf 17248821465) (lf 1130493675550572552) (lf 17248821465) (lf 17248821465)) (node (lf 3375389) (lf 74772159791112) (lf 3375389) (lf 3375389))) (node (node (lf 963870386419851398) (lf 1144052852273938499) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 4362592305) (lf 810743595673223214) (lf 4362592305) (lf 4362592305)) (node (lf 1974501) (lf 1062934733740933134) (lf 1974501) (lf 1974501)) (node (lf 3490145) (lf 6124994650483552600078) (lf 3490145) (lf 3490145))) (node (node (lf 6641602578041397330052) (lf 900805692616146972) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 972888033719779464) (lf 1135006070466002996) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 17248952557) (lf 882796796832153638) (lf 17248952557) (lf 17248952557)) (node (lf 131952335355932) (lf 1062930883168305172) (lf 131952335355932) (lf 131952335355932)))) (node (node (node (lf 10134610055) (lf 1135002774548742190) (lf 140748628820006) (lf 10134610055)) (node (lf 35737416622121) (lf 9298122870339612098590) (lf 35737416622121) (lf 35737416622121)) (node (lf 5973401685) (lf 1080980472223924296) (lf 5973401685) (lf 5973401685)) (node (lf 9445881521099197104318) (lf 1099008061853302892) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1155209) (lf 112161125417036) (lf 8781623065464292442182) (lf 1155209)) (node (lf 1564827) (lf 9371909852132142661672) (lf 1564827) (lf 1564827)) (node (lf 1990887) (lf 1130534357481406472) (lf 1990887) (lf 1990887)) (node (lf 3227943) (lf 8707836055084459556872) (lf 3227943) (lf 3227943))) (node (node (lf 1269899) (lf 1080956280014962716) (lf 1269899) (lf 1269899)) (node (lf 97926681115943859833552900) (lf 7527172397661583638574) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1941613) (lf 972862741596012564) (lf 1941613) (lf 1941613)) (node (lf 3309941) (lf 7969741115451901263886) (lf 3309941) (lf 3309941))) (node (node (lf 127005875314855) (lf 8265096193911231774748) (lf 127005875314855) (lf 127005875314855)) (node (lf 129756131000460) (lf 7527136373262611120182) (lf 129756131000460) (lf 129756131000460)) (node (lf 139104664576181) (lf 107762541953072) (lf 139104664576181) (lf 139104664576181)) (node (lf 900809546275553310) (lf 7231871356900223533078) (lf 900809546275553310) (lf 900809546275553310))))) (node (node (node (node (lf 1204359) (lf 918826693899681832) (lf 1153052356557783062) (lf 1204359)) (node (lf 3288670217) (lf 8264898036627138740254) (lf 3288670217) (lf 3288670217)) (node (lf 16309182611) (lf 7896161326730020814902) (lf 16309182611) (lf 16309182611)) (node (lf 17114783959) (lf 107762542051396) (lf 17114783959) (lf 17114783959))) (node (node (lf 9597722763) (lf 864791194952532022) (lf 1062957271447273520) (lf 9597722763)) (node (lf 103915996881045) (lf 9297942731852075089960) (lf 103915996881045) (lf 103915996881045)) (node (lf 1826971) (lf 131955623100494) (lf 1826971) (lf 1826971)) (node (lf 9482770506746634698944) (lf 666607517010395144) (lf 9482770506746634698944) (lf 9482770506746634698944))) (node (node (lf 99516339626117) (lf 16106766403) (lf 9076870070726705397868) (lf 99516339626117)) (node (lf 12685058221) (lf 7527091331768779194412) (lf 12685058221) (lf 12685058221)) (node (lf 16443613413) (lf 85221547048972) (lf 16443613413) (lf 16443613413)) (node (lf 3473729) (lf 738667310071709708) (lf 3473729) (lf 3473729))) (node (node (lf 1843359) (lf 8264925057125391384604) (lf 1843359) (lf 1843359)) (node (lf 118210990497927) (lf 1135039059170656302) (lf 118210990497927) (lf 118210990497927)) (node (lf 9298240007368016167116) (lf 85222218137622) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 878296495806578716) (lf 675621313334919188) (lf 878296495806578716) (lf 878296495806578716)))) (node (node (node (lf 4630618117) (lf 810742495423397932) (lf 140748494602276) (lf 4630618117)) (node (lf 59926672416805) (lf 1080962877219045406) (lf 59926672416805) (lf 59926672416805)) (node (lf 1098997070630109380) (lf 9371864829330008408128) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 2105591) (lf 1130522267014070342) (lf 2105591) (lf 2105591))) (node (node (lf 112710479093899) (lf 900827140743299136) (lf 140753998102576) (lf 112710479093899)) (node (lf 100617327796375) (lf 1080963977401778216) (lf 100617327796375) (lf 100617327796375)) (node (lf 1024029) (lf 1144046261109768278) (lf 1024029) (lf 1024029)) (node (lf 3326217) (lf 8707601867903835865096) (lf 3326217) (lf 3326217))) (node (node (lf 47832447049751) (lf 1144031961552699459) (lf 47832447049751) (lf 47832447049751)) (node (lf 8523341855) (lf 963864884029276204) (lf 8523341855) (lf 8523341855)) (node (lf 1892519) (lf 1130493675953225742) (lf 1892519) (lf 1892519)) (node (lf 3457359) (lf 8707754992490189996044) (lf 3457359) (lf 3457359))) (node (node (lf 88253503491431971867082756) (lf 8264961085922410414108) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 48933166948361) (lf 7822320306140008218676) (lf 48933166948361) (lf 48933166948361)) (node (lf 140203907735727) (lf 972867689868099620) (lf 140203907735727) (lf 140203907735727)) (node (lf 918841536836894748) (lf 972858889278455828) (lf 918841536836894748) (lf 918841536836894748)))) (node (node (node (lf 2617319431) (lf 819750800632234030) (lf 140748494864420) (lf 2617319431)) (node (lf 61026049777679) (lf 900806792127774750) (lf 61026049777679) (lf 61026049777679)) (node (lf 119311441649815) (lf 9371954901322555981888) (lf 119311441649815) (lf 119311441649815)) (node (lf 9445872513900345131196) (lf 134150821412944) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 9961593097067773902854) (lf 918844288233209928) (lf 9002983993249698086980) (lf 9961593097067773902854)) (node (lf 532533) (lf 7822338313941447966760) (lf 532533) (lf 532533)) (node (lf 942181) (lf 137997836484616) (lf 942181) (lf 942181)) (node (lf 3440927) (lf 882780299124572168) (lf 3440927) (lf 3440927))) (node (node (lf 5972877333) (lf 7822131141761518780444) (lf 5972877333) (lf 5972877333)) (node (lf 140750441922748) (lf 7084369475098456277038) (lf 140750441922748) (lf 140750441922748)) (node (lf 1974473) (lf 140754333843470) (lf 1974473) (lf 1974473)) (node (lf 3195245) (lf 1153003977508569102) (lf 3195245) (lf 3195245))) (node (node (lf 8412526040113556504708) (lf 918820091125661724) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1679437) (lf 9298113875234985246772) (lf 1679437) (lf 1679437)) (node (lf 16577896691) (lf 91269867634726) (lf 16577896691) (lf 16577896691)) (node (lf 1134992876326379548) (lf 1153040261795479572) (lf 1134992876326379548) (lf 1134992876326379548)))) (node (node (node (lf 13355901063) (lf 900827139937992756) (lf 1153029267886997542) (lf 13355901063)) (node (lf 1466419) (lf 9372080983420424912926) (lf 1466419) (lf 1466419)) (node (lf 6510288981) (lf 1144046260170244168) (lf 6510288981) (lf 6510288981)) (node (lf 141304359002337) (lf 140753327317100) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 10134659219) (lf 954875284275494988) (lf 1153052359779008582) (lf 10134659219)) (node (lf 2056371) (lf 1135039058768003112) (lf 2056371) (lf 2056371)) (node (lf 1925315) (lf 1130538755527983112) (lf 1925315) (lf 1925315)) (node (lf 3391789) (lf 9076861008551869251592) (lf 3391789) (lf 3391789))) (node (node (lf 12684861589) (lf 7379472334386467536924) (lf 12684861589) (lf 12684861589)) (node (lf 117111478853765) (lf 7822338317239982850094) (lf 117111478853765) (lf 117111478853765)) (node (lf 13429720636300764741676) (lf 1071941933398343700) (lf 13429720636300764741676) (lf 13429720636300764741676)) (node (lf 3342711) (lf 140747018207246) (lf 3342711) (lf 3342711))) (node (node (lf 127005338427527) (lf 1080981568782778396) (lf 127005338427527) (lf 127005338427527)) (node (lf 61028197523471) (lf 8265006136212335362102) (lf 61028197523471) (lf 61028197523471)) (node (lf 16443547861) (lf 10402529328) (lf 16443547861) (lf 16443547861)) (node (lf 963857187447791646) (lf 972859988790083606) (lf 963857187447791646) (lf 963857187447791646)))))) (node (node (node (node (node (lf 90119) (lf 131954482855966) (lf 882787995705966614) (lf 90119)) (node (lf 8486322024707295297670) (lf 1135039057962696732) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 53331750412361) (lf 8265042165009354391606) (lf 53331750412361) (lf 53331750412361)) (node (lf 139104664330421) (lf 138004547862576) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 4899020805) (lf 1008905283517022260) (lf 972868784883367974) (lf 4899020805)) (node (lf 16308936883) (lf 7527046293573482151976) (lf 16308936883) (lf 16308936883)) (node (lf 14564384981) (lf 8265096220299510841420) (lf 14564384981) (lf 14564384981)) (node (lf 141304358904033) (lf 140754334629998) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 7748434236364146507923) (lf 131955087138892) (lf 1108004263508508752) (lf 7748434236364146507923)) (node (lf 4362575917) (lf 8264925065921484406828) (lf 4362575917) (lf 4362575917)) (node (lf 8929278100447367282850) (lf 1130484879725854732) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3211569) (lf 6051198665889813790732) (lf 3211569) (lf 3211569))) (node (node (lf 157234323775502) (lf 8264916049926136627228) (lf 157234323775502) (lf 157234323775502)) (node (lf 7822338331541218279556) (lf 963865983540903982) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 130307900154029) (lf 140747891441684) (lf 130307900154029) (lf 130307900154029)) (node (lf 3416479) (lf 7969885230639977381902) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1597579) (lf 963862690173468712) (lf 7969741127546529169444) (lf 1597579)) (node (lf 92919873962120) (lf 8264916051025648255006) (lf 92919873962120) (lf 92919873962120)) (node (lf 48933972254741) (lf 9298167919530025418806) (lf 48933972254741) (lf 48933972254741)) (node (lf 140204310421719) (lf 1130533261996294212) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 24740957888523) (lf 954863187500105782) (lf 140750776483888) (lf 24740957888523)) (node (lf 1098981675319574676) (lf 7527082322370501181480) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1663131) (lf 1135030259721961550) (lf 1663131) (lf 1663131)) (node (lf 3227907) (lf 675614714117668872) (lf 3227907) (lf 3227907))) (node (node (lf 954848892909928580) (lf 1008922875703066708) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 16980091037) (lf 9298023798844391161900) (lf 16980091037) (lf 16980091037)) (node (lf 15369543845) (lf 1071941932861472780) (lf 15369543845) (lf 15369543845)) (node (lf 3227973) (lf 891789696731316236) (lf 3227973) (lf 3227973))) (node (node (lf 1843393) (lf 7527082315773431414812) (lf 1843393) (lf 1843393)) (node (lf 8486466154191170060422) (lf 7896026217641687826484) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9298240007367613317292) (lf 1071941933532561430) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 878300893853155356) (lf 738671705970737172) (lf 878300893853155356) (lf 878300893853155356)))) (node (node (node (lf 11074084997) (lf 918828892922937388) (lf 1153029267752779812) (lf 11074084997)) (node (lf 130304812884133) (lf 819741998834958366) (lf 130304812884133) (lf 130304812884133)) (node (lf 1761367) (lf 1135012667535769664) (lf 1761367) (lf 1761367)) (node (lf 2105561) (lf 1098987171132375110) (lf 2105561) (lf 2105561))) (node (node (lf 13758603405) (lf 963875879145463872) (lf 9002902928456405270596) (lf 13758603405)) (node (lf 1107989974220161174) (lf 1080969474959999016) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 14967038111) (lf 698134917183275016) (lf 14967038111) (lf 14967038111)) (node (lf 3326221) (lf 747672310303211528) (lf 3326221) (lf 3326221))) (node (node (lf 118208171532423) (lf 1135030264486920288) (lf 118208171532423) (lf 118208171532423)) (node (lf 12819292335) (lf 8265105209906579554348) (lf 12819292335) (lf 12819292335)) (node (lf 16577781927) (lf 882790748645785614) (lf 16577781927) (lf 16577781927)) (node (lf 3391829) (lf 8707836057283482812428) (lf 3391829) (lf 3391829))) (node (node (lf 99517413531813) (lf 864776895597117468) (lf 99517413531813) (lf 99517413531813)) (node (lf 110514274869385) (lf 7896125296833490157620) (lf 110514274869385) (lf 110514274869385)) (node (lf 1080995317913796782) (lf 1130534359360454692) (lf 1080995317913796782) (lf 1080995317913796782)) (node (lf 954870333855924252) (lf 882786896194338836) (lf 954870333855924252) (lf 954870333855924252)))) (node (node (node (lf 2617434119) (lf 918841538044854318) (lf 9076861023945032040484) (lf 2617434119)) (node (lf 855780147877691534) (lf 9298077834343338311710) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8191327264458147414166) (lf 7822338331533634011208) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 210015244697662) (lf 1130533263338471512) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 11745222791) (lf 131954817695811) (lf 972886377069412422) (lf 11745222791)) (node (lf 1564861) (lf 1008898681950814248) (lf 1564861) (lf 1564861)) (node (lf 843811) (lf 85221278613512) (lf 843811) (lf 843811)) (node (lf 3195173) (lf 7969885227341442498568) (lf 3195173) (lf 3195173))) (node (node (lf 5972860937) (lf 6715371533333206204444) (lf 5972860937) (lf 5972860937)) (node (lf 1663171) (lf 1080963977804431406) (lf 1663171) (lf 1663171)) (node (lf 1925227) (lf 747682760227078164) (lf 1925227) (lf 1925227)) (node (lf 3244399) (lf 738668409583337486) (lf 3244399) (lf 3244399))) (node (node (lf 88859811084653856798556166) (lf 9298077833243826683932) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 130305886871749) (lf 1080987067951611956) (lf 130305886871749) (lf 130305886871749)) (node (lf 68727329169461) (lf 1130533259983028262) (lf 68727329169461) (lf 68727329169461)) (node (lf 756694358199435294) (lf 7231862349700968775702) (lf 756694358199435294) (lf 756694358199435294))))) (node (node (node (node (lf 77978150488493595035746308) (lf 783718705078321192) (lf 7969885235038023893014) (lf 77978150488493595035746308)) (node (lf 22542605918217) (lf 6420223629252828135454) (lf 22542605918217) (lf 22542605918217)) (node (lf 1513262256791076940) (lf 7822338321638029361206) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 13798732086116386258998) (lf 138005084799024) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 13490004103) (lf 131953475477556) (lf 9076770953051996094502) (lf 13490004103)) (node (lf 1482805) (lf 1080958479843557416) (lf 1482805) (lf 1482805)) (node (lf 15101272277) (lf 1080981572004003916) (lf 15101272277) (lf 15101272277)) (node (lf 17249050817) (lf 7231763262812585050120) (lf 17249050817) (lf 17249050817))) (node (node (lf 3557007381) (lf 1144026466477916236) (lf 1108016358136594512) (lf 3557007381)) (node (lf 4094009373) (lf 7527082324569524437036) (lf 4094009373) (lf 4094009373)) (node (lf 7852564549) (lf 747682759690207244) (lf 7852564549) (lf 7852564549)) (node (lf 3178809) (lf 6051207673089068548108) (lf 3178809) (lf 3178809))) (node (node (lf 14966579351) (lf 6641611578635998052380) (lf 14966579351) (lf 14966579351)) (node (lf 1630279) (lf 9298113871936450363438) (lf 1630279) (lf 1630279)) (node (lf 139104396091597) (lf 1130494776001740822) (lf 139104396091597) (lf 139104396091597)) (node (lf 3506559) (lf 8781623034677966864398) (lf 3506559) (lf 3506559)))) (node (node (node (lf 1089541) (lf 131952670957608) (lf 882795691481890852) (lf 1089541)) (node (lf 15772000427) (lf 783713201815928862) (lf 15772000427) (lf 15772000427)) (node (lf 134704470319301) (lf 9298059838636526469184) (lf 134704470319301) (lf 134704470319301)) (node (lf 140204310323383) (lf 1107993270875504708) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 9887797112474035109892) (lf 131953610481718) (lf 17180524592) (lf 9887797112474035109892)) (node (lf 1499191) (lf 1080962877890134056) (lf 1499191) (lf 1499191)) (node (lf 1024097) (lf 1080987070099095636) (lf 1024097) (lf 1024097)) (node (lf 3449251) (lf 7969669054559328321544) (lf 3449251) (lf 3449251))) (node (node (lf 1237015) (lf 1135023662652096579) (lf 1237015) (lf 1237015)) (node (lf 4362592287) (lf 7896107278036934131756) (lf 4362592287) (lf 4362592287)) (node (lf 7449927719) (lf 1107970729880502284) (lf 7449927719) (lf 7449927719)) (node (lf 3162439) (lf 140746883989516) (lf 3162439) (lf 3162439))) (node (node (lf 319523) (lf 8264952078723155656732) (lf 319523) (lf 319523)) (node (lf 48933166964805) (lf 7527136372163099492404) (lf 48933166964805) (lf 48933166964805)) (node (lf 13503516619794991923246) (lf 747687708499165220) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 864776894858919964) (lf 7969732111551181389844) (lf 864776894858919964) (lf 864776894858919964)))) (node (node (node (lf 13221601413) (lf 954857689941966892) (lf 8781541981979301953572) (lf 13221601413)) (node (lf 1062944631225090188) (lf 9297978755151535980574) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 65426780905495) (lf 9298113881832055013440) (lf 65426780905495) (lf 65426780905495)) (node (lf 2056435) (lf 140754334302278) (lf 2056435) (lf 2056435))) (node (node (lf 112711552835717) (lf 131954280783936) (lf 1062957271447371844) (lf 112711552835717)) (node (lf 4362526773) (lf 7822320299542938452008) (lf 4362526773) (lf 4362526773)) (node (lf 193520556769360) (lf 1130484879457419272) (lf 193520556769360) (lf 193520556769360)) (node (lf 3326223) (lf 1153012773199069192) (lf 3326223) (lf 3326223))) (node (node (lf 963857191810515078) (lf 138554572824700) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 17114325167) (lf 9298167914032467279916) (lf 17114325167) (lf 17114325167)) (node (lf 16175128745) (lf 85221681266702) (lf 16175128745) (lf 16175128745)) (node (lf 3318163) (lf 666610815545278478) (lf 3318163) (lf 3318163))) (node (node (lf 99517413499013) (lf 1080969474154692636) (lf 99517413499013) (lf 99517413499013)) (node (lf 119310502109321) (lf 963869282075787316) (lf 119310502109321) (lf 119310502109321)) (node (lf 16175194349) (lf 140754334023716) (lf 16175194349) (lf 16175194349)) (node (lf 1008895937198424092) (lf 7969885233938512265236) (lf 1008895937198424092) (lf 1008895937198424092)))) (node (node (node (lf 10134560903) (lf 1008901984982138926) (lf 972868784883105830) (lf 10134560903)) (node (lf 1071961176664227982) (lf 1080980469405351966) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 9076798001593970114710) (lf 131954817744968) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9445881521099734106334) (lf 140751985139800) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 9597722761) (lf 1135017070347386952) (lf 1107994367903793222) (lf 9597722761)) (node (lf 2056381) (lf 8265105207707556298792) (lf 2056381) (lf 2056381)) (node (lf 1876163) (lf 1062934733338279944) (lf 1876163) (lf 1876163)) (node (lf 3326245) (lf 1062924286098538504) (lf 3326245) (lf 3326245))) (node (node (lf 1286299) (lf 7822176177757792567324) (lf 1286299) (lf 1286299)) (node (lf 97926090784102505085681668) (lf 8265006131814288850990) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16040943819) (lf 891797948303196180) (lf 16040943819) (lf 16040943819)) (node (lf 3482023) (lf 9076536752677232869390) (lf 3482023) (lf 3482023))) (node (node (lf 96218610196615) (lf 131951864954908) (lf 96218610196615) (lf 96218610196615)) (node (lf 112713499443340) (lf 1144046258828066868) (lf 112713499443340) (lf 112713499443340)) (node (lf 16443662549) (lf 1130538757541249062) (lf 16443662549) (lf 16443662549)) (node (lf 819744752982736926) (lf 9076536757075279380502) (lf 819744752982736926) (lf 819744752982736926))))) (node (node (node (node (lf 1335429) (lf 864783498371137576) (lf 8781623039076013375510) (lf 1335429)) (node (lf 3288670245) (lf 7379454321087469649950) (lf 3288670245) (lf 3288670245)) (node (lf 14295916691) (lf 9298077847537477845046) (lf 14295916691) (lf 14295916691)) (node (lf 16577880279) (lf 17181925424) (lf 16577880279) (lf 16577880279))) (node (node (lf 900812293645844612) (lf 1135014320561684532) (lf 891820483057057840) (lf 900812293645844612)) (node (lf 7852171285) (lf 783718699374067752) (lf 7852171285) (lf 7852171285)) (node (lf 1827027) (lf 1144046260438679628) (lf 1827027) (lf 1827027)) (node (lf 17248952545) (lf 666607514862911496) (lf 17248952545) (lf 17248952545))) (node (node (lf 99516339626131) (lf 116561319460942) (lf 1153051261475323992) (lf 99516339626131)) (node (lf 12953559213) (lf 9297969755648862617644) (lf 12953559213) (lf 12953559213)) (node (lf 2007269) (lf 882790748511567884) (lf 2007269) (lf 2007269)) (node (lf 3350935) (lf 738667307924226060) (lf 3350935) (lf 3350935))) (node (node (lf 12953313437) (lf 783712102304301084) (lf 12953313437) (lf 12953313437)) (node (lf 98531217821732469624815622) (lf 1080987067548958766) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 139104127590573) (lf 1130511268676403222) (lf 139104127590573) (lf 139104127590573)) (node (lf 756694358065217564) (lf 6124994653782087483412) (lf 756694358065217564) (lf 756694358065217564)))) (node (node (node (lf 4630585349) (lf 783720904101576748) (lf 1062939679261065252) (lf 4630585349)) (node (lf 8633859947400709554314) (lf 7822230222052832739358) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 119311307415701) (lf 8265060184905422045248) (lf 119311307415701) (lf 119311307415701)) (node (lf 17249001717) (lf 108862053679174) (lf 17249001717) (lf 17249001717))) (node (node (lf 11610988683) (lf 1144014371850010678) (lf 1099008059235991600) (lf 11610988683)) (node (lf 7986405399) (lf 7527091329569755938856) (lf 7986405399) (lf 7986405399)) (node (lf 696349) (lf 9372081013107238862932) (lf 696349) (lf 696349)) (node (lf 3211529) (lf 7231862342004387381256) (lf 3211529) (lf 3211529))) (node (node (lf 5838725143) (lf 131955757334595) (lf 5838725143) (lf 5838725143)) (node (lf 8523341879) (lf 1080976072298299436) (lf 8523341879) (lf 8523341879)) (node (lf 1958119) (lf 698140415144149006) (lf 1958119) (lf 1958119)) (node (lf 3342663) (lf 1153029266142167052) (lf 3342663) (lf 3342663))) (node (node (lf 1466531) (lf 7084369465202851627036) (lf 1466531) (lf 1466531)) (node (lf 48933166964745) (lf 1080969475765305396) (lf 48933166964745) (lf 48933166964745)) (node (lf 132507192090799) (lf 1130511269615927332) (lf 132507192090799) (lf 132507192090799)) (node (lf 900827138327379996) (lf 747678907372978196) (lf 900827138327379996) (lf 900827138327379996)))) (node (node (node (lf 1105927) (lf 131952939393068) (lf 972867685371740196) (lf 1105927)) (node (lf 26941189316623) (lf 1080969474288910366) (lf 26941189316623) (lf 26941189316623)) (node (lf 1540295949585793046) (lf 9371909865326282195008) (lf 1540295949585793046) (lf 1540295949585793046)) (node (lf 141304224719085) (lf 138004547862608) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 25840603750411) (lf 1135014321366990912) (lf 140750642348100) (lf 25840603750411)) (node (lf 532535) (lf 9298059825442386935848) (lf 532535) (lf 532535)) (node (lf 140752589668568) (lf 747682759421771784) (lf 140752589668568) (lf 140752589668568)) (node (lf 3391773) (lf 972852292208689160) (lf 3391773) (lf 3391773))) (node (node (lf 7896026205551422750854) (lf 6346391615862070296604) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1441187619047702576) (lf 8264952088618760306734) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 16175112361) (lf 1071941932995690510) (lf 16175112361) (lf 16175112361)) (node (lf 3514795) (lf 675618012652552206) (lf 3514795) (lf 3514795))) (node (node (lf 8412526040113757855906) (lf 7822320292945868685340) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 15772262603) (lf 7896161325630509187124) (lf 15772262603) (lf 15772262603)) (node (lf 140753663541484) (lf 1130511269750145062) (lf 140753663541484) (lf 140753663541484)) (node (lf 131951864864796) (lf 1071938082557263892) (lf 131951864864796) (lf 131951864864796)))) (node (node (node (lf 11208351879) (lf 1135002771931029550) (lf 7305793449980110340134) (lf 11208351879)) (node (lf 35737416605737) (lf 1080987066475216926) (lf 35737416605737) (lf 35737416605737)) (node (lf 6510288983) (lf 1080987069293789256) (lf 6510288983) (lf 6510288983)) (node (lf 9408965512754617893054) (lf 1130537662727225452) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 9530605704) (lf 112163272900684) (lf 1153040265150922822) (lf 9530605704)) (node (lf 2056383) (lf 1080987067146305576) (lf 2056383) (lf 2056383)) (node (lf 1892547) (lf 1098963530357309448) (lf 1892547) (lf 1892547)) (node (lf 3260711) (lf 8781623031379431981064) (lf 3260711) (lf 3260711))) (node (node (lf 1286173) (lf 9297915703657241051164) (lf 1286173) (lf 1286173)) (node (lf 117111747322053) (lf 900815588220796974) (lf 117111747322053) (lf 117111747322053)) (node (lf 68726792478797) (lf 1130522263658627092) (lf 68726792478797) (lf 68726792478797)) (node (lf 3211639) (lf 1153012773601722382) (lf 3211639) (lf 3211639))) (node (node (lf 127004935774343) (lf 1080980469271134236) (lf 127004935774343) (lf 127004935774343)) (node (lf 61028331806791) (lf 864791189248278582) (lf 61028331806791) (lf 61028331806791)) (node (lf 16980549861) (lf 138001863180336) (lf 16980549861) (lf 16980549861)) (node (lf 900827138461597726) (lf 747680006884605974) (lf 900827138461597726) (lf 900827138461597726))))) (node (node (node (node (lf 1335431) (lf 918841537642201128) (lf 747687701318516772) (lf 1335431)) (node (lf 92919941079177) (lf 6420241643651337650206) (lf 92919941079177) (lf 92919941079177)) (node (lf 8929188018558074372242) (lf 1080980471015964726) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 17114783927) (lf 138001863278660) (lf 17114783927) (lf 17114783927))) (node (node (lf 13624254603) (lf 864791188510081078) (lf 140750642249776) (lf 13624254603)) (node (lf 134702859460757) (lf 9371729708147047514152) (lf 134702859460757) (lf 134702859460757)) (node (lf 1728715) (lf 1135023662652096590) (lf 1728715) (lf 1728715)) (node (lf 3162371) (lf 7969660047360073564168) (lf 3162371) (lf 3162371))) (node (node (lf 117108525670533) (lf 16107724878) (lf 9076897092324469669996) (lf 117108525670533)) (node (lf 12685058205) (lf 7896026213243641315372) (lf 12685058205) (lf 12685058205)) (node (lf 15906676933) (lf 137998105182220) (lf 15906676933) (lf 15906676933)) (node (lf 3522881) (lf 7969732107153134878732) (lf 3522881) (lf 3522881))) (node (node (lf 15101075615) (lf 1080959578549895196) (lf 15101075615) (lf 15101075615)) (node (lf 127008023044231) (lf 7084369478396991160372) (lf 127008023044231) (lf 127008023044231)) (node (lf 9298240007368016167084) (lf 137998776270870) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 783715955829489692) (lf 7969669061156398088212) (lf 783715955829489692) (lf 783715955829489692)))) (node (node (node (lf 4630683653) (lf 819749701120606252) (lf 7305793448880598712356) (lf 4630683653)) (node (lf 59926672416781) (lf 9297969747952281223198) (lf 59926672416781) (lf 59926672416781)) (node (lf 972894631594852500) (lf 954868679756595264) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 2023641) (lf 1062958374113345606) (lf 2023641) (lf 2023641))) (node (node (lf 10537246853) (lf 918839882200670272) (lf 891820483728162884) (lf 10537246853)) (node (lf 135802505322647) (lf 7379562412976084877352) (lf 135802505322647) (lf 135802505322647)) (node (lf 15101321431) (lf 9372081014206750490710) (lf 15101321431) (lf 15101321431)) (node (lf 3178765) (lf 9002749773083725561864) (lf 3178765) (lf 3178765))) (node (node (lf 100615985488019) (lf 131956429054048) (lf 100615985488019) (lf 100615985488019)) (node (lf 12953575607) (lf 1008900880974069804) (lf 12953575607) (lf 12953575607)) (node (lf 16577847527) (lf 747682759824424974) (lf 16577847527) (lf 16577847527)) (node (lf 3178833) (lf 1153030365653811212) (lf 3178833) (lf 3178833))) (node (node (lf 88255274414894044227608610) (lf 1080963976596471836) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 48933703852041) (lf 7896107282434980642868) (lf 48933703852041) (lf 48933703852041)) (node (lf 140203773485231) (lf 1130522264732368932) (lf 140203773485231) (lf 140203773485231)) (node (lf 89620667285532) (lf 1062930883168043028) (lf 89620667285532) (lf 89620667285532)))) (node (node (node (lf 4764803079) (lf 864786796906020910) (lf 8707836070477622345764) (lf 4764803079)) (node (lf 91277957943850287122169870) (lf 7896107270340352737310) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 135804250415255) (lf 1135039060378615872) (lf 135804250415255) (lf 135804250415255)) (node (lf 1153060609606975676) (lf 138005084799056) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 9961593105863866925062) (lf 109964249645128) (lf 9076770969544670511172) (lf 9961593105863866925062)) (node (lf 434217) (lf 8265060171711282511912) (lf 434217) (lf 434217)) (node (lf 827427) (lf 882790748243132424) (lf 827427) (lf 827427)) (node (lf 3473695) (lf 7969876220142187741192) (lf 3473695) (lf 3473695))) (node (node (lf 188425) (lf 8264852999531353325596) (lf 188425) (lf 188425)) (node (lf 565315) (lf 7379517380278345973806) (lf 565315) (lf 565315)) (node (lf 1974441) (lf 698140415546802196) (lf 1974441) (lf 1974441)) (node (lf 3244397) (lf 6125057700878335901710) (lf 3244397) (lf 3244397))) (node (node (lf 1368103) (lf 7822338307344378200092) (lf 1368103) (lf 1368103)) (node (lf 59928820162629) (lf 9371900851529957670964) (lf 59928820162629) (lf 59928820162629)) (node (lf 16443662547) (lf 137999850012710) (lf 16443662547) (lf 16443662547)) (node (lf 1135014318951071772) (lf 9076861015148939018260) (lf 1135014318951071772) (lf 1135014318951071772)))) (node (node (node (lf 13356032135) (lf 918833285130903604) (lf 891803991053746214) (lf 13356032135)) (node (lf 3691421747) (lf 6420241649148895789096) (lf 3691421747) (lf 3691421747)) (node (lf 5973385289) (lf 954875276826361932) (lf 5973385289) (lf 5973385289)) (node (lf 141304359002305) (lf 140754334613612) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 12013707411) (lf 963882476215304259) (lf 1153055658313941062) (lf 12013707411)) (node (lf 1400987) (lf 6641611587432091074604) (lf 1400987) (lf 1400987)) (node (lf 1925283) (lf 140747891343368) (lf 1925283) (lf 1925283)) (node (lf 3457325) (lf 1153051256106614792) (lf 3457325) (lf 3457325))) (node (node (lf 846763051944411276) (lf 7527046286976412385308) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 125908377247941) (lf 1080976072432517166) (lf 125908377247941) (lf 125908377247941)) (node (lf 139104396091627) (lf 1130534358286712852) (lf 139104396091627) (lf 139104396091627)) (node (lf 3449251) (lf 7305793436785970806798) (lf 3449251) (lf 3449251))) (node (node (lf 127005875298439) (lf 9298122869240100470812) (lf 127005875298439) (lf 127005875298439)) (node (lf 1504246261309030414) (lf 1080969475899523126) (lf 1504246261309030414) (lf 1504246261309030414)) (node (lf 16443547829) (lf 16844980272) (lf 16443547829) (lf 16443547829)) (node (lf 1008895937332641822) (lf 1062931982679670806) (lf 1008895937332641822) (lf 1008895937332641822)))))) (node (node (node (node (node (lf 548871) (lf 1134993975838007326) (lf 7969876227838769135638) (lf 548871)) (node (lf 1384489) (lf 1144046257217454108) (lf 1384489) (lf 1384489)) (node (lf 53331750395977) (lf 1080973873946099766) (lf 53331750395977) (lf 53331750395977)) (node (lf 134705544077493) (lf 130852286480432) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 4899282953) (lf 1008905279020490804) (lf 1071947978161913894) (lf 4899282953)) (node (lf 12282388627) (lf 774711500119310376) (lf 12282388627) (lf 12282388627)) (node (lf 123709622509769) (lf 1080980472492359756) (lf 123709622509769) (lf 123709622509769)) (node (lf 141304358904001) (lf 1130538762775740532) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 1220629) (lf 1135019267223158860) (lf 140751984590928) (lf 1220629)) (node (lf 4362575901) (lf 1080959579623637036) (lf 4362575901) (lf 4362575901)) (node (lf 1876069) (lf 698140415009931276) (lf 1876069) (lf 1876069)) (node (lf 3244337) (lf 7231790286609372577804) (lf 3244337) (lf 3244337))) (node (node (lf 1288063580368977934) (lf 1080958479038251036) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 8412634141899923931268) (lf 131953072914478) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 139104396091621) (lf 140754333892628) (lf 139104396091621) (lf 139104396091621)) (node (lf 3359103) (lf 1153030365788028942) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1335443) (lf 963877533915988008) (lf 8707610890496253411364) (lf 1335443)) (node (lf 3154485291) (lf 1080958479172468766) (lf 3154485291) (lf 3154485291)) (node (lf 64327403610133) (lf 900825483825446976) (lf 64327403610133) (lf 64327403610133)) (node (lf 140204310421687) (lf 1071964473856475204) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 42333143932939) (lf 963870386754863158) (lf 118753162035248) (lf 42333143932939)) (node (lf 1098977826827436180) (lf 7822230227550390878248) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1126021966727823514) (lf 138554572243022) (lf 1126021966727823514) (lf 1126021966727823514)) (node (lf 3293443) (lf 7231799291609604079624) (lf 3293443) (lf 3293443))) (node (node (lf 954862087519248530) (lf 1008922871206674499) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 9298023808193998979228) (lf 7527172396562072010796) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1892455) (lf 1130534357749841932) (lf 1892455) (lf 1892455)) (node (lf 3260741) (lf 76971183046668) (lf 3260741) (lf 3260741))) (node (node (lf 123158188507292) (lf 810733700068573212) (lf 123158188507292) (lf 123158188507292)) (node (lf 1035945575395639430) (lf 8264961099116549947444) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1957999) (lf 1107970730551590934) (lf 1957999) (lf 1957999)) (node (lf 819744752848519196) (lf 7231862348601457147924) (lf 819744752848519196) (lf 819744752848519196)))) (node (node (node (lf 13221568645) (lf 918841537910636588) (lf 891802891542118436) (lf 13221568645)) (node (lf 130303739076749) (lf 7896026205547059920926) (lf 130303739076749) (lf 130303739076749)) (node (lf 65426915254343) (lf 7896161332227578953792) (lf 65426915254343) (lf 65426915254343)) (node (lf 140753999134936) (lf 1107994370387132486) (lf 140753999134936) (lf 140753999134936))) (node (node (lf 13758734477) (lf 1008911876090257472) (lf 9076689904751377694788) (lf 13758734477)) (node (lf 1107986125593821334) (lf 9298023796645367906344) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 17114587295) (lf 1130480481410842632) (lf 17114587295) (lf 17114587295)) (node (lf 3162383) (lf 7969741112153366380552) (lf 3162383) (lf 3162383))) (node (node (lf 118209782210711) (lf 1144037459110920259) (lf 118209782210711) (lf 118209782210711)) (node (lf 12819292319) (lf 1080981569856520236) (lf 12819292319) (lf 12819292319)) (node (lf 15503777959) (lf 1130511268139532302) (lf 15503777959) (lf 15503777959)) (node (lf 3424599) (lf 1153040261258608652) (lf 3424599) (lf 3424599))) (node (node (lf 95119098552453) (lf 7822284264148849655836) (lf 95119098552453) (lf 95119098552453)) (node (lf 14564270279) (lf 8265060178308352278580) (lf 14564270279) (lf 14564270279)) (node (lf 1144046262788374702) (lf 1130537657895387172) (lf 1144046262788374702) (lf 1144046262788374702)) (node (lf 963859940924637212) (lf 7969876226739257507860) (lf 963859940924637212) (lf 963859940924637212)))) (node (node (node (lf 4764917767) (lf 95668451000366) (lf 1153051257985663012) (lf 4764917767)) (node (lf 1071961176664260774) (lf 963857187447881758) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 9076798002144061571222) (lf 1080976074177347656) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 210015244632126) (lf 1071975468972752984) (lf 210015244632126) (lf 210015244632126))) (node (node (lf 11745353871) (lf 131954818703432) (lf 1062958370958999622) (lf 11745353871)) (node (lf 1548467) (lf 8265096200508301541416) (lf 1548467) (lf 1548467)) (node (lf 106994141370981130044981282) (lf 137997836746760) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3227941) (lf 9002902895471056437256) (lf 3227941) (lf 3227941))) (node (node (lf 729109) (lf 7084306414808068325404) (lf 729109) (lf 729109)) (node (lf 1728707) (lf 7527136368864564609070) (lf 1728707) (lf 1728707)) (node (lf 7449976939) (lf 1130494775867523092) (lf 7449976939) (lf 7449976939)) (node (lf 3285391) (lf 7969732108252646506510) (lf 3285391) (lf 3285391))) (node (node (lf 88859811120682653817520134) (lf 9371864809538799108124) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 112713566560397) (lf 9298167918430513791028) (lf 112713566560397) (lf 112713566560397)) (node (lf 13724936101522781798484) (lf 1071947981182058534) (lf 13724936101522781798484) (lf 13724936101522781798484)) (node (lf 783713201077731358) (lf 7305649325995941199894) (lf 783713201077731358) (lf 783713201077731358))))) (node (node (node (node (lf 1106053) (lf 878297596123529256) (lf 1153030366324899862) (lf 1106053)) (node (lf 3288670247) (lf 6641584558137745408030) (lf 3288670247) (lf 3288670247)) (node (lf 1513262256791060552) (lf 7896125297933001785398) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 13798700558169410289718) (lf 135250333057072) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 11342520453) (lf 131954483036212) (lf 1153040263003439142) (lf 11342520453)) (node (lf 3557187621) (lf 6715398561528040243240) (lf 3557187621) (lf 3557187621)) (node (lf 14564368585) (lf 9298122895628379537484) (lf 14564368585) (lf 14564368585)) (node (lf 141304224686305) (lf 7969633025762309292040) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 5704491029) (lf 1144026463994478659) (lf 140753461166160) (lf 5704491029)) (node (lf 8389107757) (lf 7822230229749414133804) (lf 8389107757) (lf 8389107757)) (node (lf 7852564517) (lf 1130494775330652172) (lf 7852564517) (lf 7852564517)) (node (lf 3211577) (lf 7969669056758351577100) (lf 3211577) (lf 3211577))) (node (node (lf 122606218043535) (lf 7084333436405832597532) (lf 122606218043535) (lf 122606218043535)) (node (lf 47834058006599) (lf 8265105211006091182126) (lf 47834058006599) (lf 47834058006599)) (node (lf 139104396091565) (lf 85222217875478) (lf 139104396091565) (lf 139104396091565)) (node (lf 98966985793588) (lf 1153040261392826382) (lf 98966985793588) (lf 98966985793588)))) (node (node (node (lf 872488965) (lf 131954482937896) (lf 891802890870849572) (lf 872488965)) (node (lf 11745452171) (lf 8264925058224903012382) (lf 11745452171) (lf 11745452171)) (node (lf 117112149942421) (lf 918839882334961728) (lf 117112149942421) (lf 117112149942421)) (node (lf 140204310192311) (lf 1130538759554515012) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 9887797121270128132100) (lf 131954483052598) (lf 1062968266563715120) (lf 9887797121270128132100)) (node (lf 3691405335) (lf 9297969753449839362088) (lf 3691405335) (lf 3691405335)) (node (lf 794653) (lf 9298167936022699835476) (lf 794653) (lf 794653)) (node (lf 3482023) (lf 1153003977105915912) (lf 3482023) (lf 3482023))) (node (node (lf 2080563219) (lf 1135023667417153620) (lf 2080563219) (lf 2080563219)) (node (lf 8523358271) (lf 1080973873275011116) (lf 8523358271) (lf 8523358271)) (node (lf 7986798663) (lf 140747891376140) (lf 7986798663) (lf 7986798663)) (node (lf 3211591) (lf 7305793435686459179020) (lf 3211591) (lf 3211591))) (node (node (lf 1351843) (lf 1080962877084827676) (lf 1351843) (lf 1351843)) (node (lf 40136939708425) (lf 864790089736650804) (lf 40136939708425) (lf 40136939708425)) (node (lf 13503584176538449985582) (lf 90170355744804) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 878307490923020316) (lf 9076536755975767752724) (lf 878307490923020316) (lf 878307490923020316)))) (node (node (node (lf 11074183301) (lf 963864884029186092) (lf 9002902910864219226148) (lf 11074183301)) (node (lf 1062952877763674252) (lf 7527136360068471586846) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1540279456911376406) (lf 9371900858127027437632) (lf 1540279456911376406) (lf 1540279456911376406)) (node (lf 2056427) (lf 118757658394704) (lf 2056427) (lf 2056427))) (node (node (lf 112711552966797) (lf 131954483134528) (lf 1071964470836330564) (lf 112711552966797)) (node (lf 3691421737) (lf 7896107275837910876200) (lf 3691421737) (lf 3691421737)) (node (lf 15101321433) (lf 698140414741495816) (lf 15101321433) (lf 15101321433)) (node (lf 3375385) (lf 882780298319101960) (lf 3375385) (lf 3375385))) (node (node (lf 963870386419851410) (lf 139654084190334) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 17114325151) (lf 1135039059036438572) (lf 17114325151) (lf 17114325151)) (node (lf 1892553) (lf 137998239399950) (lf 1892553) (lf 1892553)) (node (lf 3375457) (lf 1153002877996924942) (lf 3375457) (lf 3375457))) (node (node (lf 125906229502117) (lf 9298023790048298139676) (lf 125906229502117) (lf 125906229502117)) (node (lf 13490495625) (lf 1008905279020580916) (lf 13490495625) (lf 13490495625)) (node (lf 141303419363565) (lf 91269867372582) (lf 141303419363565) (lf 141303419363565)) (node (lf 1008892084880957468) (lf 1153030366190682132) (lf 1008892084880957468) (lf 1008892084880957468)))) (node (node (node (lf 11208302727) (lf 1008901980485607470) (lf 1098969576328527910) (lf 11208302727)) (node (lf 26941189365801) (lf 9298113863140357341214) (lf 26941189365801) (lf 26941189365801)) (node (lf 1777753) (lf 1144024264971239496) (lf 1777753) (lf 1777753)) (node (lf 9445881521099734106302) (lf 140754334449752) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1171597) (lf 1144024267454660680) (lf 140750776565830) (lf 1171597)) (node (lf 1564851) (lf 1080981569588084776) (lf 1564851) (lf 1564851)) (node (lf 1876131) (lf 1130533257969762312) (lf 1876131) (lf 1876131)) (node (lf 3162407) (lf 1098953083654373384) (lf 3162407) (lf 3162407))) (node (node (lf 1302683) (lf 7895963154052764991516) (lf 1302683) (lf 1302683)) (node (lf 97926681079912863791333380) (lf 1080969475362652206) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040943787) (lf 85222083919892) (lf 16040943787) (lf 16040943787)) (node (lf 3195253) (lf 1153011674090078222) (lf 3195253) (lf 3195253))) (node (node (lf 127005338443943) (lf 1134992876326469660) (lf 127005338443943) (lf 127005338443943)) (node (lf 129756131049612) (lf 9372080995515052818484) (lf 129756131049612) (lf 129756131049612)) (node (lf 16443662517) (lf 140748629696550) (lf 16443662517) (lf 16443662517)) (node (lf 819741998096760862) (lf 1153011674626949142) (lf 819741998096760862) (lf 819741998096760862))))) (node (node (node (node (lf 1597573) (lf 900812295390167080) (lf 1153040261929697302) (lf 1597573)) (node (lf 26940786647049) (lf 7527028273677414498334) (lf 26940786647049) (lf 26940786647049)) (node (lf 16309215443) (lf 963870381587415094) (lf 16309215443) (lf 16309215443)) (node (lf 16577880247) (lf 891820488761327684) (lf 16577880247) (lf 16577880247))) (node (node (lf 1006739467) (lf 1144013272338382900) (lf 107757508788272) (lf 1006739467)) (node (lf 64324987297813) (lf 7895990182247599030312) (lf 64324987297813) (lf 64324987297813)) (node (lf 1827019) (lf 9372081008709192351820) (lf 1827019) (lf 1827019)) (node (lf 17248952513) (lf 7231790284410349322248) (lf 17248952513) (lf 17248952513))) (node (node (lf 117108525670547) (lf 123151745400899) (lf 1153052360986968152) (lf 117108525670547)) (node (lf 12953559197) (lf 9371756731943835041836) (lf 12953559197) (lf 12953559197)) (node (lf 1876165) (lf 1130511268005314572) (lf 1876165) (lf 1876165)) (node (lf 3375425) (lf 7231862344203410636812) (lf 3375425) (lf 3375425))) (node (node (lf 15100797085) (lf 7822203199355556839452) (lf 15100797085) (lf 15100797085)) (node (lf 98531217821735768159698950) (lf 9298167915131978907694) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 130307497500845) (lf 891797948437413910) (lf 130307497500845) (lf 130307497500845)) (node (lf 878294296783290396) (lf 675621311187435540) (lf 878294296783290396) (lf 878294296783290396)))) (node (node (node (lf 1409392645) (lf 878297596391964716) (lf 1098968476816900132) (lf 1409392645)) (node (lf 1417261) (lf 7896017198347805163550) (lf 1417261) (lf 1417261)) (node (lf 134704738771093) (lf 1080976073640476736) (lf 134704738771093) (lf 134704738771093)) (node (lf 2023669) (lf 138001997496390) (lf 2023669) (lf 2023669))) (node (node (lf 13758472331) (lf 900825489529700416) (lf 1108015258624950320) (lf 13758472331)) (node (lf 65424633258023) (lf 7896026211044618059816) (lf 65424633258023) (lf 65424633258023)) (node (lf 1024077) (lf 1080987070233313366) (lf 1024077) (lf 1024077)) (node (lf 3227913) (lf 738665111048454152) (lf 3227913) (lf 3227913))) (node (node (lf 5838921751) (lf 131955758227542) (lf 5838921751) (lf 5838921751)) (node (lf 4228243487) (lf 9298077842039919706156) (lf 4228243487) (lf 4228243487)) (node (lf 2023655) (lf 1130485979371716622) (lf 2023655) (lf 2023655)) (node (lf 3457353) (lf 891789697402585100) (lf 3457353) (lf 3457353))) (node (node (lf 1351717) (lf 7379517370382741323804) (lf 1351717) (lf 1351717)) (node (lf 48933703852101) (lf 9298023803242437673012) (lf 48933703852101) (lf 48933703852101)) (node (lf 140203907735783) (lf 891802896575283236) (lf 140203907735783) (lf 140203907735783)) (node (lf 918823944650850332) (lf 882786895388868628) (lf 918823944650850332) (lf 918823944650850332)))) (node (node (node (lf 1006706695) (lf 1135001675037114412) (lf 1098968476817162276) (lf 1006706695)) (node (lf 61026184060967) (lf 9298023791147809767454) (lf 61026184060967) (lf 61026184060967)) (node (lf 119311441748119) (lf 1080987068756918336) (lf 119311441748119) (lf 119311441748119)) (node (lf 141304224653501) (lf 130852286480464) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 43433863667727) (lf 1144019866924638272) (lf 8707836088069808390212) (lf 43433863667727)) (node (lf 450601) (lf 9371846801737359360040) (lf 450601) (lf 450601)) (node (lf 843877) (lf 1130494775062216712) (lf 843877) (lf 843877)) (node (lf 3359007) (lf 1098953083654111240) (lf 3359007) (lf 3359007))) (node (node (lf 1543675913) (lf 7084261378811794538524) (lf 1543675913) (lf 1543675913)) (node (lf 17248559295) (lf 1080962878292787246) (lf 17248559295) (lf 17248559295)) (node (lf 1876169) (lf 1130534357884059662) (lf 1876169) (lf 1876169)) (node (lf 3539297) (lf 7305586271203111387150) (lf 3539297) (lf 3539297))) (node (node (lf 8412490009117514285188) (lf 8265042150715703230492) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13758980235) (lf 8265096207105371308084) (lf 13758980235) (lf 13758980235)) (node (lf 1990771) (lf 891803996086911014) (lf 1990771) (lf 1990771)) (node (lf 131954482839580) (lf 1098959680724140052) (lf 131954482839580) (lf 131954482839580)))) (node (node (node (lf 13355835527) (lf 819754099167117364) (lf 882796791798988838) (lf 13355835527)) (node (lf 1369121227842879528) (lf 9298167906335885885470) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 5973401673) (lf 9298167929425630068808) (lf 5973401673) (lf 5973401673)) (node (lf 17249067261) (lf 1108015261108060268) (lf 17249067261) (lf 17249067261))) (node (node (lf 1204243) (lf 954875276826345507) (lf 9076861042636729712710) (lf 1204243)) (node (lf 1466539) (lf 9298167911833444024360) (lf 1466539) (lf 1466539)) (node (lf 1892515) (lf 1130537656016338952) (lf 1892515) (lf 1892515)) (node (lf 3309863) (lf 9002983960264349253640) (lf 3309863) (lf 3309863))) (node (node (lf 1279055281468375052) (lf 6641602571436743295004) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 125907840344261) (lf 1080973873409228846) (lf 125907840344261) (lf 125907840344261)) (node (lf 68726792233005) (lf 1062934734143586324) (lf 68726792233005) (lf 68726792233005)) (node (lf 3252619) (lf 78070694674446) (lf 3252619) (lf 3252619))) (node (node (lf 100617059360903) (lf 9298113862040845713436) (lf 100617059360903) (lf 100617059360903)) (node (lf 44535523106831) (lf 7822284278442500816950) (lf 44535523106831) (lf 44535523106831)) (node (lf 16980549845) (lf 108862053597232) (lf 16980549845) (lf 16980549845)) (node (lf 918821190502998046) (lf 7969741119849947774998) (lf 918821190502998046) (lf 918821190502998046))))) (node (node (node (node (lf 1597575) (lf 92369916117032) (lf 7231871364596804927524) (lf 1597575)) (node (lf 11342766245) (lf 6641602572536254922782) (lf 11342766245) (lf 11342766245)) (node (lf 1744981) (lf 9298113876334496874550) (lf 1744981) (lf 1744981)) (node (lf 16577781975) (lf 972885282054144068) (lf 16577781975) (lf 16577781975))) (node (node (lf 13624270987) (lf 900819991971561526) (lf 108857020432432) (lf 13624270987)) (node (lf 134702322458773) (lf 6715425583125804515368) (lf 134702322458773) (lf 134702322458773)) (node (lf 2056403) (lf 131955757334606) (lf 2056403) (lf 2056403)) (node (lf 3187075) (lf 1153002877594271752) (lf 3187075) (lf 3187075))) (node (node (lf 117110136348821) (lf 138546787237955) (lf 1153056760375722092) (lf 117110136348821)) (node (lf 16980091061) (lf 7527136367765052981292) (lf 16980091061) (lf 16980091061)) (node (lf 15906676901) (lf 972862741059141644) (lf 15906676901) (lf 15906676901)) (node (lf 3547567) (lf 9002749775282748817420) (lf 3547567) (lf 3547567))) (node (node (lf 1581213) (lf 9297942725255005323292) (lf 1581213) (lf 1581213)) (node (lf 1035945575462789314) (lf 7379517383576880857140) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 8855504637150434525356) (lf 972862741730230294) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 878297595318222876) (lf 8707538824106122330132) (lf 878297595318222876) (lf 878297595318222876)))) (node (node (node (lf 4630814725) (lf 864785697394393132) (lf 882795692287361060) (lf 4630814725)) (node (lf 59926403915789) (lf 7084369466302363254814) (lf 59926403915789) (lf 59926403915789)) (node (lf 1098997070630109332) (lf 963875879145553984) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 2105589) (lf 1130533262130511942) (lf 2105589) (lf 2105589))) (node (node (lf 11610988677) (lf 918841539252813888) (lf 7969885260326791331908) (lf 11610988677)) (node (lf 135801968320663) (lf 7527136365566029725736) (lf 135801968320663) (lf 135801968320663)) (node (lf 17114603743) (lf 1135039062526099552) (lf 17114603743) (lf 17114603743)) (node (lf 3195149) (lf 1153011673687425032) (lf 3195149) (lf 3195149))) (node (node (lf 118208171532435) (lf 131956428505155) (lf 118208171532435) (lf 118208171532435)) (node (lf 12953575599) (lf 131952938696748) (lf 12953575599) (lf 12953575599)) (node (lf 16040911047) (lf 1130494775464869902) (lf 16040911047) (lf 16040911047)) (node (lf 3211601) (lf 972854491232206860) (lf 3211601) (lf 3211601))) (node (node (lf 88255274378863047984037892) (lf 9297978754052024352796) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 99135164195684672269221896) (lf 1080973873811882036) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 140203773452463) (lf 1062939682415673380) (lf 140203773452463) (lf 140203773452463)) (node (lf 107212853329948) (lf 1098959680723877908) (lf 107212853329948) (lf 107212853329948)))) (node (node (node (lf 1543626759) (lf 900815593925050414) (lf 8781623046772594769956) (lf 1543626759)) (node (lf 91277957943849737030778894) (lf 7822338308443889827870) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 135804653068439) (lf 1144046259633373248) (lf 135804653068439) (lf 135804653068439)) (node (lf 1153060609606910140) (lf 17181139024) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 9961593105864873598986) (lf 954873077803057219) (lf 1153040265016705092) (lf 9961593105864873598986)) (node (lf 532521) (lf 1080976072029863976) (lf 532521) (lf 532521)) (node (lf 876647) (lf 1130511267736879112) (lf 876647) (lf 876647)) (node (lf 3490079) (lf 9002893888271801679880) (lf 3490079) (lf 3490079))) (node (node (lf 5972877321) (lf 1080950782456741916) (lf 5972877321) (lf 5972877321)) (node (lf 581699) (lf 819750794927980590) (lf 581699) (lf 581699)) (node (lf 16174882985) (lf 1130485979774369812) (lf 16174882985) (lf 16174882985)) (node (lf 3309933) (lf 738668407435853838) (lf 3309933) (lf 3309933))) (node (node (lf 30239724216359) (lf 7896125283639350624284) (lf 30239724216359) (lf 30239724216359)) (node (lf 44535388872717) (lf 8265105214304626065460) (lf 44535388872717) (lf 44535388872717)) (node (lf 16577880275) (lf 972868789379727398) (lf 16577880275) (lf 16577880275)) (node (lf 1144003926019784732) (lf 1153052356423565332) (lf 1144003926019784732) (lf 1144003926019784732)))) (node (node (node (lf 7305658333200028598407) (lf 954862087988478004) (lf 7969885243834116915238) (lf 7305658333200028598407)) (node (lf 92487031301390908245950482) (lf 6641602578033813061672) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 6510288969) (lf 131955086180428) (lf 6510288969) (lf 6510288969)) (node (lf 17249067249) (lf 1099009161364930670) (lf 17249067249) (lf 17249067249))) (node (node (lf 14161191059) (lf 1008918473160097859) (lf 1062968266563715152) (lf 14161191059)) (node (lf 2056363) (lf 7379481350381815316524) (lf 2056363) (lf 2056363)) (node (lf 1990851) (lf 140754333794312) (lf 1990851) (lf 1990851)) (node (lf 3457327) (lf 1153055654153191432) (lf 3457327) (lf 3457327))) (node (node (lf 1302559) (lf 774704903049543708) (lf 1302559) (lf 1302559)) (node (lf 117111747289221) (lf 9298077843139431333934) (lf 117111747289221) (lf 117111747289221)) (node (lf 132507057873101) (lf 1098963531162615828) (lf 132507057873101) (lf 132507057873101)) (node (lf 3187075) (lf 882783597659455502) (lf 3187075) (lf 3187075))) (node (node (lf 8486322024707362447522) (lf 1080987066340999196) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1504262753983447054) (lf 9298023804341949300790) (lf 1504262753983447054) (lf 1504262753983447054)) (node (lf 16443416757) (lf 118757658394672) (lf 16443416757) (lf 16443416757)) (node (lf 1008893184392585246) (lf 1071939182068629526) (lf 1008893184392585246) (lf 1008893184392585246)))))))
set_option maxRecDepth 524288 in
private def p31091 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14ac1fd8392a4970d7c925525988522a9a925c2130a664964914c2b12441080e9118eb704063c6e1b1853907920e8a22cc1b108b11ca68f480dc8e4747342ec860f0e521be2350c623058d080e9118eb7208e492c91485610a9e0f441e79055207e080c81180f31e3603c481886a11ec9080e0d88203057e41640798f1b007603c47b28063241e1c8c3975229a08e487c82a92632046498490f9055040e48a4928c06924a1498e82a822124c3025402181671f55492e7f4924b07a2497e0b09054a4bb0c54124524ba08e3fa4033816102b241547d5863d0086416404a82070442492c811525b8c4611a21c4c36107111a8610786a0a4b3480c1ca52578726495606e92538d961cc28f6c4eb0b891a862998069035a0d7c12a809703ca47b437886f902fe1e0438a86a10e6a0e5422291d5029a3eac07b8037001946f681180f120623d94107825515662a448eb834505ee0992377d1bd0ddd491e1b0804d248d49469079203239b06b48e6524f8ace15ea8f3c53906c60f1c8f3524d89ea13dc015524b86be0ae48f992212407480c399524986c6144c02683c3248f0fa41c3524587ce129a8c2c3630a6e0f1c8c252438c261412920c05d241d48fe2e69232a47b0f0c2b147298e2a1dea354c1b10405179e01a842323fa179c35487288e471e0439191fd20b7415c31f905aa4771ccc2d6874d0ed148e60af9054a46f06b402d91cd8a62473291ac2570b5948ce2b485c4a437017490d863d0112416435c82b30e9a1bdc91052318b9a48be29a85c4a45b17348b2521986c24862915c5cd0b8948a690690588c2308c4181460d8c2213843065227806a47f2912c53906c60f1c1d15223a43e47ea90cc051243148860d6853303cd487e322905aa43700b401a8031243548760448157005a00d490dcfab207e10d41b0851724330f2c1c4521784aa079290ac25301d5484e399920303c948460bc80492349483e1af852f088e0e52906c63b20b5482e007801f0a4210cc1c45209886a0492903c7490e5d48160ae8fe8a4071d3437b5201892e0faa8ffc25703c947f61ae850d08460dc28fdc16920a911ae0bd85a488d311a424a846aa2c701f48b151f98822119a8fbc5db0a4214128fac52108660f3238ec3610e3947ce297844d072947c60c691d4a3df1d3435c42c980da0252163c2c705de0b228f6c1ad04aa07948f5c0d923d31bcc365c7770d95479e22d83a4a3cb004c007814aa3c7003c0a6439f86c60e7a155c07707450a9e15582e7054d478619d91df8cca1cee897818288b301f439d415388b20e7a0a7c1530036053a8eec61d230d074e0d7804b03a5169607d81228b43169427585a08dfb1db437e51db8a4a076a8ecc42f094d475e1a282c0a3ab03ec0a641bf835600e411f81bea3a7047c15251d1867e45628e7c4130bc11dbe3c0876ea37301748dc51cd8566079a8e5c01d0a094726299839386be0e4a8e3c6e90ee31d9c3b851c585020c0a8e1c051024947060d885410a0946fe2e486b28dcb022437287810d691c1e3bb8706a37b1dfc38151bba3661cf28dcc35f07261cb6044872d0efe1aca8dbc22904c946d61488d80879b0d841e680470711177e282864d0bbe129a329c3090ca50dbe1ae836ea3671dfc39651b1894a0fb28d7c2b3156546b60d581bea35709942e245dd8c9a17728d4c6c10dcd17762ee84a6a34f181432e51a581f604928d1c4c7069e19ca8d0c37507d9467e32584c30c5e19c28cec3330266060a8cdc33701ae06128bec32b22f9466630085f10a09465e32485f70cc146561a18672a327114432fc6ad0db504ae324865d0cbe176c28d8504824f049c009812a8d47003435186a0a32315b41ec518f8c96184c33884950bc11df63c3874e8da31df4368518d869a19d28c5c5170705462628c821f0ac5461e1a4866ea30b11641d25183885a129a8c0c289060545fe14082c2a2fb0c241aa517b804205328bcc0fb02a119d63258674a2ef0d840d78053005545d620884a68ee70f0c37647638efe1d8a354c6a90ee545ce6ab8d55094d45c62928053070d45be3a68728a2db1e0437246ed8a7245aa355c6ab0dd902860b980a087430d8c1d0516b86c60e8a8aec1b122b9458e1b19162a2bb14ec10146d7a2ba1b5a8b4c5a704d5459e1fe86af8d5e1b728b2c5690b81458e2a383a2a2c315141014205836208128afc0fb029545763c4874ea2b7047408b802aa2b308a413543a786c60e9a8abc3630a8e0e9a8aac1b10a8e08128a9c7250d831ddc36047398f121ce23aec7770eb94546324865e8e931e04391473b8a8e080a003c007000214242bd836f0eba1ddc39246af8d5e1cea37dc7850df51d1e3aa87488d5b1ab43a3514f8e521d34375466f8c9619ba8a6c5690b39452e29e85c0a29308a413344318862129a27cc4f309f217028a3c4e909d617028a2c1b3036a0c0a8a1c229049d45061eb84a6a27f192419185990cc11b563c286d4a27b071418d8248a2770d941b384a6a2730a043acc22906360c0a38ec52107111ac637185c98efe1bba2e3c5c709e2172234fc6b10e39139e34f875909cd1bfe3b686fea26f03ec0155135882210fa899c71722631e2436b512f8f1a1b7e3aa86de8f0f1e243c3512d85ce0b0a895c31b049544a61aa91278f0e1e2438b5125865a060a891c3d507d544862b882fd094d) (ReplayFast.packedGroup 6 0x19147b7528587ee018c9349281206214ec100825301c21b2436587490e620e4c26b852f20863c84941c3df06dd4a0603183f71e26407c8c8809701b649fe36486cb0e921cc493ec36f09ae0e4a93cd1e9015a004c036814d02fe054493b83a100860104023802d04063d8c78c903d1f52025c1ef902f033649bc29d820104a649e41b687210e4a1b1c36080df015e0fe411e904d209649ee28985cd0ac549e620f842509264122937c2ad24e63d8c78c902f24de408293bc06d074202b402382030f0a1914101905324eb0eac8225273a042083c81752718c861102937c09700c20954937526d9ec60eac7b0526980c6499c39886cb01b6038404b82551e2947a604780aca3233c4c1ef901e813b02741f3919098d7018412a81e523d20382056c06d04060e8463582c90442191405691f724d21914103926d055a40ac8e49203244102b6322806d074247dc056926987ee3dba056c06d07420b24103822101e647dc1d5924706be02b403683a1044247dc92386451ede03cc110820724d144b6896835a815b40b43c480aca4d349a4935c645205549a6299825503ca1bcc36580dd012e191479140ada05a145c31e80aca3ef19148294c6b840601b41d0809501e6081c110927124d631ac1fb8f671eba49447b6863b1edd31ae634926908ea059c63591f703364752935c3a124d549c6101926b0762491c7b390331e3a40941fb8255012e14cc8d3526b9ec640848178f1900c2095404b926b01f647540a8817f055a49be06c91e903c149b60a78c0103320b54613526ba092059c7d45269a48e3d9c81990250a660954890d121239148e628e8386806f00dc35152298ab218f432185e10a0940e61a282c2815b3e947af901d1e2a40e48168037035a025c8e683870de20f6c35286a3021202b2902c5350ba2158c3409146816702cc01551f7a48e3e947a58fa323e7499c2998255224146f629a91649ed30fdc1fa8f68a34f03748f481e4a2431cd437c81e4a0ab150410047858f0a41241d590408f0b0edc1d8903c8e531ca40f44781855a053a3bfc56723791de62a383a4883b44ec20e477780d645aa2f3c3bb0bcd1db629590548ecf0f2c91c475580d248123a9c64f22411c8e15987228e9b0d848fb474186be47ca39bc06924511c7e32491a6837b06ac0de41c38356070a0ddc1ab037507060d581c086db0d741b6437386ba0dca0f4c1ad03d107860d681e0872b0d7c1ca41e5835a07920f1c1ad03c50e461af8390872f0d7c1cb46e18e3e1b8238ac7550ea51b3638a86cc8d8b1c5436246bb8e2a1aea353c74d0d4d1cce3a687328d871d3436147138eda1cda171c78505c51c2e3b387788d7f1ddc3a0427f8f0209fa352c7810d7d1a763bf869c85c71c4c171427f8e1609fa006c6a500191a7634e800c8d4f1a9c00652678a6601a41fb8392a4cb14fc1cf526180c64982910c069244149061da924085570d8c15551db835e476a8e7c64d239d06fe28581bea39301a48e4519186ca46428cac64b2329462e1b0918aa31314ec8c4410582e204122f0c64d0bc108d60d982348cdb192c33646718c9619c2339c64b0ce508060d8820083ff06c40ff43d986ca0f620bec16d02f9076e0d781da83b306bc0ec41d5835e07520ebc1af03ad0e161b0838487170d841c545718c9e15c232ec6490cb9196e324865a8cb3192432c43a586c60e920c8c16f032119863248660870f0d841c3438386c20e0a818c07920610e8e2a183a2a33f0d248cf51a38c96468a8aac07d22a945c61b09170a48f018c0348f5ca4470bdc17882c2a43f1044231446b853a11aa909c6c70e41094626c85ac849b09341748250a41b0f148b5520780e245aa8ffc09701b9479e29f916a857b481c1c9418b857a062c0a5518d8a3a491a89cc3452271458614681288df31c5437c505b87ae0fba82cc4c3231940c60d882bf22c1054e2a181528e8b1e143a245dd86be40c220ec5dd094e040c20e5057835a096c0f2437186ba0dc20f3c1ad03cd41560d6926104b6484a823c051005540fe0bc8122a06311241ca5023835a47fa7f4c5690cd6170235cc74d0d7202227b2c6b904ee1d343844eb780f6479a3bdc53906c63d921d1c36300f611841d242038ef614e410183a906c63adc03883a29ecb0ea41d14eb7a4463ada391c21300b614c4391477b9eca3adc3bd905b20a91dee3bd8f651d6e01bc811806d1fd20ac4823853300aa18f4321905920ae11342ec860f0ef21d9c37a9229041e40c27b2d04704060ed41d79055207e1e247b2505b8ef601b40b08fe88eb71e043ad477ba08e487c818820320aa0eb481f83a9076a3adc932902300d214cc107920d20b2111c15991cd0df21c543bd860f0bb2416a932c04724bf088404a524b82fe053291cc04701291b1e3bf86c68ecb1ddc3b2521d847a14241f1924ea4371bbc13b5219804203aa8fdc043012946f62d686f90e2a1daa3c4c5170f113eae0c4814c9ecb058c7d54789886a4862388c7890e220b8a101c203237a01dc7b280711d6e01ec7f4807d2046015400f923920620f1c29c8211243a1ae43a686f723f614c40a99058a42f156428251bda37a080a8fdc1ad0422485a8ded1fb00da3fa492f806f00da0f4404590231fd20ac48de52058892492a8fdceb7208e47ec90280792046084c90d52638a2615a42e6859ea4c3)) (q (ReplayFast.packedGroup 6 0x3f947899253072105ee06d806304060fdc01b822100de03cc29d820104a602b41e783d1075240c40bd8f1d20c2025c297925682f7018c1fb842102f647540bf80df250a1b2c01d8731241e3c820bdc17b00c60fdc04b803b01ba3fbc36584250e62483c7d7442180c63c5c821809724aa483a070c06f0362010c07d91f123aa05bc0c9826b0b4a0ba417f822f054600ac1b280e082f7059c78240db806e088403780f30a761aa41568201015a0f3c1e483a90406036c81e8f19012e0f7c01d84d90e6a0984817926f209617342b485c10cc61874828817b1fce112c30687750e9210841b6417b8a26088403780f31e3236e46db853b04021aa41a282bb06063ea40bd80430b4a44e418f859c89b30f3c1e4903d044201bc0798f190076080c1ef809701b614ec100825307521364130902f24de412c2e685690cae3f9c02f8fef0846413c31f90528caf144c110806f01e60f2478c83cf207a36e46db80db0a760804354834507a20ea4101903105760c0c0488fa908d603ec0bd86470246195c89c859c9f5300ec1ef8fa9084a0db439290530d82195c05782370b391366110806f01e63c6410183df012e14ec1008253209a13647f3805f2561136611080f31e3200ec1ef903120a214a4817840b0e7e1cf43a4876309b20dba7f2d04108923f927f7c09707be484a7f1c33d06b53f8601d83df0e5f102c39f873d0e9246cc93e44d989b21cba7d2c06324c2096492a4fa385020a827b7c54504013d7614491ce9e273f9478b805f23fd1e061308302886308c4282441d86260a8a070c4310839037e070800501bd1cd68ab92928e5f09642d646f988720e2a207c03700de455a15ec44b1fcd036e1e483d1209100de01b80ad01b60f447b340db806e3d7410180ad18d60f247b192471ebe0ea41e78f6101b63da415e8533079e3d841d480f31e0200ec1ef840f0e7e1cf43a491b306da11cc1ca42bd9ede174410792b481b7472439886bf08160f7c0798f00806f02b401b80db07a2409206dc203006e3fbc03183f7015a0ea406d8fe108920e4439886bf079e03cc15e44e58bfe10ea15ed1910815036e1d4806d01e60f3c789806307ee407c8c8803b250205fc8ea8fa3084a036c1b684e5057900de7f78063015a0ea410192670e6a1be4299803704aa07a41fb87310d9603840998fef00c602b41d4820324ce1cd437c8533006e09541fb87310d96037404b8781255d00de7f78203015a0ea401b8fe3079e40b407992670e5e06b403183f706be49a478a8097007604bc3514037a4ce1cbc0d6806307ee0d7c03680f324d23c540bf809723aa05347d280f7006d1e063c080e09fdf02b47f783c9204149be2848097007608f48a9c0af22a60dba7f7c203015a02341e483cf207a0f44824902f04aa01840d683a901e63fbc0b08fe69fdf3c641ef803b012e0d749378fa9084a0db439086c70d3a3fbc06c526fa3aa03ec0bf926f02a14ad623a8aeea5630374363873d08154a860bf92758996069a3c0c17f0f0207a2936c42506d9492e1a48302a3ef13e431951f380da475206dc35d012e0f7c06d872106d9036e363869d01b63fbe07b924a98d7024c0564bb980c247ca056c0ad18d601bc5dc8f51044202540219274977331ac03787791fde02b410182210a760254100802d008e0104021825325322ee41fb91f69773080c0568fef18d601bc3bc8221012a00b402380410a760804129929900862b2c9368643054e2ee2909c0dd24260db25dcc2dd17714a667f38fe51e1a0fdc031809707be49fe93f80dca50f04640824c6b9fde02b46358f5f250e3d747a8820f25320584163863d1ecd4a1e9478f631eba14cc7a88065040e1cdc37b8733072a1124943526b86b60b9c1604c6b815a31ac7f0816124d64092635c203015a3fbc95083f7251e4ac4079926924ce1cd437c853300c604cc0f4825502c231ac81952b38a1a0dc2958d2670e621b2c03183f71fc6095406e8097255f03cc78652a1815a4a82956c12f01b14a869478fe720a619149504a5d948229740998c02948304dc09a8a40a557079c9018394a55304dc1ca52a7812e4a2a952cacf026a285294ccacf026e2aca939c25503c949b60ac81611f593fbe0568fef1ea2080c939928f24da1e2493ac1591e953fbe93980ad04063fbc0378779044202548fd80472532191493a91f782b23ea2394c53304aa1ca27f7c20324e64a3c05686451fde47dc1d592a5203e1e240ac8fa2a54b49cc94791f718d7080c1fb864518d640ea006c00d01b931ae1078c6a8e871d0c06e529d808e4a5628b838698d719140568fef00be414c29987370dee1ccc1cb903b026a31aa945c255234d49ce101928b24e63d9c94783b11ec54a2e94a804724bf01bc92f4743881a1b343a15273840602b4947929d24e64a2c02f92a107620fdc81285330e6e31ac37b92a38e6604d41cb52a182c2412294fc44d20c13fb67f584471fd94a7681983b1205d4a6e5c2813b16bd4a667f383ab1fc90036365800ca52f1124634444b8892112c8285295a51e1e12949c3f907ee4132948c4390e394a3e03883a0a4e749cc1d89033041e4092946c4c703214a2e7f583b11fcd4a261eb80a0a4f336dc6dc84a6a4ef0bdc16551e98d4e1bda056c20300da02b4009802d008e01040219277029a05fc8f49279250a3d2c0b392879ece) (ReplayFast.packedGroup 6 0x9fc0c486b28eab00241b885af1fca43dc78086571df600b40198035006200bc83290e11fba3d240d7821f06c21e2404d8fe72122444c3aa9019226f01cc89b5285a3b20e22810c0ff005516be81083cb0b5d4a0e81e8faf06e20024129826321224a0629981e4a043408485b526fa07a09fa810c6571df63ebc81e83a921c200d481090650a2249fc9378f48a4ff1b947b65021a1c2408487b86571df600d478083a9207a3ebc1b8821f04fe42443598533031317248d98f6303ca079c1ca901904a60ab42228188a07b195c77d805900ba406481e90f6a43301d42104189831201cc90c81549f5701cc7d5502186e201dc8108008a4df03bc1b85109897e19c27f2c07723cd3c0600486571df63c0488483a923ce3f9487b51099e02002488490f7204314fc1d390210b5d442632b8efb2212454a929c429256544260048f0106e2103c84885dd01f614cc32b8efb00b63ebc1b881891f56457c22282ad25553e4635c86f69e030dc403985dc881f01d42074371a4de49f432b8efb1f22015c93f90e1006a022435a874924a6177478084d706e20dbc20f92111e920f7c8844f01a4fa195c77d8f9100ae49fc870803501121acc2e48f01212249cc85b527d8cae49f477d527fa4a60d4e1a98789222549be78090910cae084c77d52538cae454c77d4db980620eec6dc511b8096075a80fc29103750a3e292828e9e03195c77d926f0cae3bec85b821b1e0241940198f9100ae49fc35a916d001644740b4816322263f743c4843721c248442888f6d1e9111ae870851108d53c0632b8efb1cf239dc10f85dd1e02407a821c04b01e9408e0278523053e0762810c45b0bb90e1602683849fdf1494029838a9e03013c8a94c6b8e0e09da2eecfef203116c60178057011116be88983538cae05a477d428f80a60e2213fcfaf0cae022477d40df809205e490885a5083e0a3478083708013195c77d80df21ee3f9488d80df21ee42dc7d780092122112c8844009851e438488d80df21ee14ac32b8efb00123ebc73c8e7700ea09e4832803304fd09e60298278855f0144948428fa236037c87b852b0cae3bec7d7803504ff46e41fa910881bf195c77d80df00b240f480c40dfa086002488480770cae3bec13f80df006a1dcc870427f8cae3bec1de83b90bba444a06fd0b72236002488480771f5e195c77d80890d6a1acc3a485c90486424413f80df1e9109fe13f804f00a2419490990e084ff39e473b86ed07864384909906504f3087c63542438a5a408a06fc0ef00133e4432b8efb001200d401890e11fba1e24810409980fa1dca005c29324a5002685b911b1f5e096432b8efb2506015c93f86b50d661d8c35b870725021b1c06f80dd0016002404c916d04ee09e42d7830506a619943c5878d0df60b8c36f8243051e060c0e082af09b609fa2d7c5af09be16c2940d28122354a0e32b8efb216e446c12c80571f5e00bc04b927f0d661b1c06e928187f2442293fc6571df6022493ec16902ba058c88990191fba3adc3c490f7075e4382937c15d203149b603d86eca4d30f6c92ac51106dd447e296802f223d494e28781c0a4271444941504d8a5600bc826520f87aa15c28ffc281058947c61b891918e561aec04451618cae058c77d515382c63f72890c0770dd9410e8218fdca23f096c830c089237e0792828c52b209b0fd48dc50438cae3bec0ab816520323adc889503d8cae3bec75b902182d2444a80fc07918d53fbe32b815d1df53fb62a382009fcf195c77d8fe5876644227d7c6571df6086c85b4fa980c24a9a7b6c039047246b27b5c3d1008a088c1644f6380ca0ac40f346578cae191488f4f5185020d141624f4b808a0252786c31b2285195e39386569a7701bc04a4657a1ee444c32b83b12211195e69d91090cae419411180450a3207647a58f0d21ee06bc0798f509ec3088c022806f18d53d461fb8063063642dc7a4824f012e0bdc1168fa5223614d47f090e106c20e2428285ff239d3d2e32b90651e4301141118f138a32075a786d10921ee024c04683a90cae419402290b71cf239dc6359091041e2ee469dc0f11f21195e0789109216e3c4c80c82151f223c3403683cf1a760fdc1fc865721ed34ee1e7806d222642dc37690f707622ee469d8aca9e2f03cc1f74f1382c2444a786d0e1007e144488990b701e203cc7c891091e920edc11c83df012e454a782c03f0a2236e41488f018e561aac0e04db9884a0dc269dc221212131ae29d85190f031aa410081d92272075a3bac52503b11cd629281d68e4f01c478d4657a3ce446a306c0710dd917763c490e089b30b1c1588ab688d700fc1b881c1083e4582225c53300d2095c1fa9120807b00f4936442184c61504102440f84c64152070cfed08924a7a06dc3470589019e03385dc815b17ac282403781b600dc7a880ad02c23d9a056c3d1015900de06d840f1ec634ec69c803700de02b41d48c6b206203cc7b68f010a5e0f447b384470a760f3c10086a91ec20ab41a282bb007602440bd8f6b02ce3d2c070846b0f0105ee2ec91fd0c1e1c2c39340db806e088403780f30a76080412980ad079e0f241e883a90406036c1fb806302f610842258f1d012e0f7c01d927e889701bc110853b0402094c07983f70842112c0b08f0c8897018c1fb80970076037494c86cb08921cc41c8442180c6))) (q (q (ReplayFast.packedGroup 6 0x93c0b9816f25f629f2355c2eb05fa093c35d92f501aa4bdc3558d091672081c104930d1a192ce628580470ace00b498591ac8d57129435d804707e20bac17e824f25ea03542b392f70d562ce428581bf26171b9c3ae93010af54bf612c82769673011c6d98b0187c6023c54246ab808e081c3558db307c62c0412b8b391b591aae103804704121aac1f1930e8d57082428582070086159c016816d12fa15ec3b086ab1672070c0868d6481ab4bdc2528d251b864c2c06a8cf1008e0fc471383e3150a082497e40d59a4a00b410b81bf0dce1b0469284a501a94c2e2858d25040e06fc375916f2616011c0288cf11447058c6bd40d587de395c1f084a5093612840b9816f1602288c05780d5262703ac8b9530b9a4a00b4252816d07e2389c1f1897d06de0dcc9858cf10086043c6bd530b8772395a97ac6bb05d60bf412784a502e205b40b99177008a013c1f892f51c4e34946788d7b07c608f44be930b03924c460868b0ca6172a1410892fda61a379a97ac4a502e605c48bb83f10d76011417582fd049e4bf497a817302de08f498583e316022ce4075884696732c0424d82f30402151433a8b390b562cc2985c23d19ba4c2c987cdd3261b14ec100530b84ae084453e52fd809e01140b9817122ee00b40e492f525fa3374984c1631ad51bbe12b852d00b609dc37781e4a5fb08f40b683e30a124874580897d161a1d7c12b916f06e6044c10f8d64a5f709640758d00a5ef4bec97b8d20a5f708e411e8dbe908f211c12c82551bcd211e252849b094234f412b91728e5705cc0b780ea8d770bac17e824f094a211c7018d110d760fbc6d7823f108a0f846fd46bb9a22380c17582fd049e12940b88173035e45dc97c802b07e237cc103836307c6142401d8df725f6236c1b780930e56336435d92fca5f70ebc1118cd8a5f305c40b992f8908f4bec17582fd049e12940b88173108e08ec11e8d09035e45dc01583f11a2a0d8c2768d1903ae4c0468d83ab260724142af88daa0c305cc0b780eb04a6418297cc1d7035e13b4015484785d60bf412792fb25f212941f89301108b05c40b98845108e00aa980d30107c20f7468a53019a360f8c70d52f985d60bf412792f902e205cc1b0917700564c04983930310114c1e1e79305a60a082410b8cd4a60b36b41088cd0a60305cc0b88361005613bc2529306a5f70bac17e824f25f212940b881731a42378c97d802b035e13bc6df8239041220249808e23260a4c1e1f78386a60b0bac17e824f2607157c42a530185d60bf412781af1b7e348411c84a506d20fc49808844a5f70bac17e824f25f2378c690817302de0d841b18e231c7a00ec2998069260636fc11c8511041246b497d86e2a607378c1b18e3d00d214cc1b08e23007613b40b9816f03ae081c1118ced075e022435992fb8b9249cc0f292151aa54be6252817102e606c4015836109da0fc497d8d2126064be46df530386c2388c11c884726030f7c72952fd80ba022297dc4a506c20fc497d84a506c20fc411d884725fa34541ee8d1aa5ff05a468f52fd86c24bf297dc4ed06c24bec11e884725fb0f8c1f08e1aa5f7342497cc21f03ad20de0b88173106e20d401552f78476342297ac045009e33140b18d028e3f0c7c38f52f38b7245aa978c57f0b121412977c68925694bb6344832525a645442f58602a5d706cc0d88264a5d304842ff8442a5cf04fc0a2802aa5cb1634208848306ea152c21d912323314b8e208848308794b4614f92d0a5c308bc13552df86c20d941f546038b0e15f428245f38be6180c28252dd87a614e41d346d78dae133296dc17d055e0fca065c0cb02f94b6624e849708cd4b5e34585f725a54b560f58268a5a70c9432e526f85d20b940f6926ea5a3148c0ed426d8c36130c338426984da0bc413452cf8b1a0faa966c1eb058d4b162dd92c4a5970d140f592c9a446099a963c4bf0d024b161a6867284bb035c2d5825ca24f449c33241ff8a8a07fa961c41902094b0618c9150a57f0cec333519589864652349c69322a145a60699168a57b1c0412e52bb8a3e075295cc61d0ce11c0636f8700a56f148c28f8660a56b0c948a852b38cfe16ec8ee52b18d164abe2fc865ca55707dc8eb52a7865e199294fc74708a14476191911c816b02fc05a802aa5330714112529385020a92948c49707dd4a3e28e8388a50b12741f752838a8207fa93ec1f724df0394132511d8d1e447291ec0d7030d47de0e282a2a2c31044232515380ea00aa88ec58f22a1444e2c880c7049d43de29e91f6a1c344bc0c250b78a860e7a848c5ab0ccd419617b824aa07b0bc412550198c1619927f3c0e704d53f768a385350ac53ebe29d81fe8e8f1d1c3c64f4988763c0602892389df704b430482c49cf307ac13247558a32075232bcb3f18fe02a44f645dd80f60e822d7c5111ed911ae10a809c86e301140eb4353842a3db213fc3c9251d062628b923c813b00fc005914f23f900262ee90b700120dc42d78fe521ee09fc35985c925061ad48b6874922c23f7407d807306a649f40c48755207a3ebc32b8efb1cf239dc93f8f4901360124075818f08d6012428b809d25090d4e8b08fdd031216bc288850f21c20abc88e427fa4fa1d549374189a0ca195c77d915300120dc42d78fe521ee3c0410f90910a661d5481e8faf0cae3bec1a990e1075e) (ReplayFast.packedGroup 6 0x141429488f70e4215942734db998ca03d417e82f302e605bc29a853b1a5f099c0754c658eee3194696cb171bfd31966f980431ad23444250846f084a10f46fd91b107be0edc0488c649a0f109456d4b398b9a15a49148562961f016c5878df70a660ecc8dc83f720c2350259bc6450cb91aee28985630387174c70940078d76001c0e18df30eef1ddc58bc6451c252c3e75b81571b1d1dde0238cd900a22c3c6b441c3800e344470186bb038608fc3bb8dae961f05946ff41c3800e1aec0e18777808a013c66c83a782c635a20e1c4a506d20fc40038d111c060f8c28486bb005a0bac17e824f038633646d783e30a1208640df86eb22de0dbc1d483af0dda37da0e1cdaf02da25f401680431ad204340b681c30dd645bc1d38372800f1aec17582fd049e12940038d21161e0fc47118b3719da011497b8777012238f472983df07562c9a3bbc0070d762cdc67687770122479a3bbc0070d762cdc67680451b7e2c3c7118d210eee00b458b477785fa0bcc10382091bc614ec10083c90eee09aa59bc0070d762c3c711802d1a422cdc6df804f0d552cde10b85af0dd647bc59b8e3d00ba0ebc0444b37842e2c5e2d786eb22de1dec9098e52961f011c0288ced0d57058c6bb445b82da2ccc1d3c10f12f9029e04b80ae800f0bac17e824f0d76001c05383a7047a129422d83ef19ca0f8459a85b18ba233f222dc3a7094a011c1f885b1008e010c6b5823d2602116a2d8c4a5008e0fc40218045047a0f8c22d8d611ade2cd40478091150a2c9c10483ab1aca35b42a092f30401116e0b6897d0086011417582f905424c421d3ccc5008e011402192f7074e18fc69743a79a06342468a82eb05f2128469482a908821aaa053c007014e116c68c853f0d7612940b8817307de16c48bb804f1a2a4c04681916b074e0f1c9718d1f084a34bc2e88c868b63029c04086bb005a4bdc684850b042e16c4587445b814e1aec10d845b076a347c3228d2e88b700b402e80890d6a1d248b6845b1a12142c587445b805a05c40b99177009e116a587d2f7235a3422586c05d02e605bc07582631a1a2c06108883b8a6641822d8c6e70e0e109e13b82530e5603d20e4c10f1ad9029e11e80070d7600b417582fd049e12940b682f9039206dc0d5850b042e3db4371883b07de109c1af805d24fe0ebc1d98e1b1cb601441548d6f052e25dc58680a702121a72213c83b010200b42d883a901ea3f9421345b1842e142c7b686eb23de1b9c360823d24fe16c400280af07c24c046a68e3507863f92213c2eb047a0bf412784270c8a392a213ce45036e0bac17c84a11c720eec70b8051055235b421f8297084e2c3a41dc63f0c861d7e0b48e6c8b5316a471a83bd1c7116a61d983b51c9d072611e86bb05d60bf412784a502e205cc2d4875f107645dc02781c907e22c0458b83e326112c5e0b6897d161a04346b585610c862c9c1dd8d72960312941f882eb02da1284330844126022c344be8b37166617940898d7e90770204112475f8b5208f4040800705d60bf4127875f260a372c2e88a8c8ebf1aec17582fd049e12940b8817322ee013c3aa83f1047a0bac17c821b054a2a1431f83e31c6116a600380d502e605bc13180ea81ab020407a4007800e086c00386bb01aa0da410a883a81ab2c04662823d05d60bf412786bb05e6035413585a9005a12940b683f119ba142490e83e30ebe25f48b784b506e52c0617e82f301aa288e078826a8d5710a414b8b0e8b5303c4678400785fa035412986bb05d6093c003802d0b52288c6628047008a345497b8d090a121aaa511c23d04ee1c143ad916d243a06fc41dc83b00a6011c668483b99ba01146d945a9894a3494678823d008e0fc45808e26800f035412986bb005a001c97b85a90a161aae8d6805998d61b9a003c2fd05e60354133826b0d760bac12784a502e205cc8bb83f1009e05cc0b8917704a600b400380590d5620ec11e82770e0a1d6c90e9308907734541d7883a8d5705cc0b8917701121ad435b87490e0e09dc11e845b9a2a340c2848db924a6347c3218d2880b33494713823d07c6087c542400782e605c48bb86ab00b201740b9817122ee05bc5118007029a116c57ec1631ad9116e02c800708b6058c3a9c1691ae5001e2b38d071b2608f41f180068d5701741d4883b0ea61aac720483b87521aac68c4753847a09dc382875b243a385c355c547055516a697b8d091b8609dc382875b243a36cc02881631ac1035697a86ab0b521d4c66882eb05fa093c35d80d525ee05cc0b78afd0d6e1c1c97e883a95fb00b4252849b09422bf4044805d00b205a493c8d891d6e36ea57ec16302d205746b08dbb1b12014475b8db3075e36da41dc0eb1a7116a635592f50b521d4e103930d260916a62d482eb05fa093c35d92f501aa159c97b850b037e1b9c3ae857b07c21c1c97e817302de03ac6a645a98d560bac17e824f0d764bd406a92f7093612942508753005a3424662850b042e46b437185c9167216a4686805b048516a62b38d090a1600b410b91ad0dc606ac00a801705d60be429d82050b5234541ae883b09ce175c28285150aaa34a41518293162520ee294852b1a5a34648c292fe8b5334240d58015002e0bac17c80510a2e340c15085050522175c41d8afd09ce14a42d48d2d0c4e2c5a97dcd0302ae341a59cc2eb05fa)) (q (ReplayFast.packedGroup 6 0xbc0848007007a12940b8817322ee0fb4213877b040e087c6eb805b01121ad435986a50b92029c121875e8ef705cc0b881af02da086c542896b103a00ac02781cd1ada0434552442780ba029401781090436109c044475f843e06bc0b881730ebe498c0e3930300551d7e25282fd09360bcc250817302de099c989418987ea102a085c05d260a1dea052c1890d6646cc2e486b5021208e411b802f000e00f4289821b0ebe042c82680a51b8615a42e692630b3a46c426e877b9b5a499c29990611a7113761b082eb05f2128473391c0814b41341af8749046e00bc252817102da126c250817322ee0fb49318e2706de135c26e850d237239fc1fb8d2d22e635ec8308de7043e0292085c749047208dc252817102da05cc6db917707da385c931835d06de390426e850d048639146eb8d2d043e35b4052c96b014a042a3afc03d0ebd06260848239046e00f40c4875f80ba016c6eb8db7043e4be40278afc83130424017818886db365c0ab8d6c8313086c044410b8e921a8c085836c82f70ee49098db8807b05cc0b88363007a06c4015800705fa0bac17c84a10a2605ec2b485cd2382062410f82490b3e16748d883790ef218542a3c5eb0bc1062628983630ad247042e68547094a0be425084590312185c1f685e10bd6166a0bdc77b02f514a62948e1f0772393a294c3bb077a386a0bdc0070dda0f1c0bd85290ba61d7a3b9c16d02de069a294c17b0dda0f1c97f817b0dda0f1c29481691c9d14a60bd86ed078e12943b983ed007a489c08482fd05d60f7c0b4821b15be087c1248dbb04722cd20bdc6ed0ee600f46788cdd19fa0f1c674817302e20d8c0d8802b005a158431d863f08b2455c67c8cf5055a1114294817a95ff332c17582f905420a4458988f78ba633f201ec77b11ee00f46728cc50a72001c2898363094a05c4250817315fe15a42e68b73035e45dc01583ed19ba013c980859f07be332c1e381c719d210f46834b73800e2bfc2e685690a26129417e82eb04924bd41f6859e95ff23dc01e8cd5198a042417e817105d60bcc0b9826719e2095c5b9917707860924668823915fd2dce6728cc5094a0fb466e83df15262dcc2af8b7c91ef00f466a820f021100f6084821b021214e4003851306c6129417e82eb007a343402d92fb11ee0fb49268d1501121ad435987490b92090c69285690b9a4c042cf859b078e092468f81af23fa14142f58d2891ef4bec01e8d0d00b604240b8817322ee0f0c47b8e5b1a4a02248df8242a5f700f468d83b9077a345468f87891d6e4bea01ec77b00794c460288d6ea61f058c6b7530b9bb60ee46e953099cae0ee47135301800e144c17e817105d605cc2b485cd0b3e158c12481c7035e00aa01ec1090a72001c2898363094a0bf417582f909421dcc1f6803d0ad217342cf859b049206bc2828e678bd6178431d865c807b00bc1b1817102e64c040d7802b009e4c2402d80890d6a1acc3a485c90486395c7138d7b07be00f49128e66a6134c040b9817106c606bc015804f1aca055c0b28d8b1d6e377a980c02f2602376c6e98dad0b5e484e8a79212a60300bc02d80890d6a1acc8b685c90486370c2d78e26a5ef376c6e98dad07be08e459352f5878623da968cd0d1bce375c40d8d3ca4a71584430472b84ce1caa926c02f006a3452913c1691c3d4876288927ea3cf46a40574f1b85d60be410f875525f217e402782a483530bac0d44e5b806600bc6844e478b8219dc95c4db9842e16ba696c04f25a11cb602e872d2481319629a85c0966f18ec67e4b0f829a0b12486c64519f9109e35b8707084e042247bcfe501e9206e04b83fb1f491e3e1bc802a872b01741ca46bb82e205b4027812489cf15a48e042979c8e392c31a8e448387073412441099a22001c252817102e6139c084802b06c237cc6fd83ed07be34b41b08df309f6144c250846f1c26174c2cd86551c1610ec21188fa8353190c59b4109838637fc17582fd035e092427e81b109ce001c2898d11094a126c1798dfb021237cc1f683df0b3e174c2e68e0704ce19cc431890d0b5623ca084c1af1b5e00e40d88dcf05d605b417c8789079635a41c484331c160aa428782970f4220e4052810904162042084c78f02da1e840d88dcf035e36bc0d48207161e070466c86eb01e2350408480610d4d070e68881af1b5e00e417582fd049213f427380070a261aec10381c30752157c2cf91b107860f3c6fb8cd900ba23dc3598088838706c46e781af1b5e0bac17e824909fa144c17982f90386167c2ce91b1071217dc705865d0c760b0c1518e0f0526205e15988768d771aec66c88171e3637da40bc817076237ea40bc6bb19b234440d78daf0362373c17582fd0492082c252816d10121e5440b80a9079e0fb440d48f78362373c0348533035e36bc0b8816f0b9246cc03383951b1e11140aa82ad0416488235dcd11035e36bc01c81b11b9e0bac17e824909ce1ddc003816d0102083402d88090f2a1aec05483a9103603d48d883c3107637da3bbc17102e649322f3c3bb0d6a1acc3a491b3244e490470586371c1d139e3bb8df318ca336458b8dff077600b400a8017000e144c6888dfb23620f7c6dc84e70b9a15a4282859b0bae19442f58e0b0a1a179a273cdff1be60d7428982f90942381c709863f0c76382c21d85e11c1e143421191fd0bb2) (ReplayFast.packedGroup 6 0x1ddc015916b01262032210c4a5008e0fb4048808f152a2a442008a9284a30e54052800502120bf40b882f302e609440c48265084234346808d0904120fdc12a8a9510ce023c015442185e60bf40c48265094a09441758395049202940028109000e109c22d83ed08420f7c26e86570472024459346579b5a491c69c853307ee025c12a925689bb05c40b9802b108a1374479445b85e60bf4132842702e205cc0238777005613f422d922b108d137611c83f71a71116e42f8093260e2032213c17102e60eac21080470eee00ac27e922b108e20d443382391ed110866d98d451ba608e41fb825516050dee17e82f30e5509460c482eb05fa0e541248007094a0d841f680a502120bcc132825106f6498c4234395814a00140848007094a0bf40b882f302e606bc8bb804507da1ddc015817b03120994128837b247e211a1bdc86510d20f7c1fb8d4484a3343468081c987ee0954434418981e200120bdc363000a042468c8e1707be03c41b18dd705fa0bcc1328d4904aa2192052c00502e205cc0528e3506c605ec0d78045005505ee6ed8d1b000a042417e82eb05e609241018239041203c41328d4d04aa29f40478836814b376c0028109014a083c68d8109000e14cc034817302de03ac6a6809725160fec72b8569245e173c72f40a585fa0bcc01ec0f104c9001617e82f302e605bc05281c9000a339401e8e3500ba09440848d1b02e205cc0d8821b02f6080c987818900560d8470d83af2439062602e818900a20ebc70d41c7852629fa0c4c239011249fc35a851122da386c80f931082f7042401e800519ca38d4128821b0a76029472b852b00ba05c40b99177043e386c35483af01121acc8d98395088a05ec8188d9b00ce18f4727417b82e20bcc17c816f161d044e6b781571b3502960028ce50212086c05280070ad200f42e685350b8a00146728e3500ba094417e82f30226099441d8dda8227001c2b485cd0a6a171413180f4814b00f40028e3519ca001c17e817105d605cc2d483af0162386c8bb8248800b062412880a5021200f400381c70802001408583df1a32044c0bd410b9c2e01741fa83f71c4e35142b485cd0a6a17141318b011ba50016052818904a2071c200810907b600f400384a505fa05c4175849b05e612840b9816f06c245dc124926302f60dec93c8e41042e08e408583f90e0a1c246a486a522da47bc07581bb0112099c00281b1015600ac08680511ad90dee252849b094205cc0b7805d07ea0fdc6e19173042e08e4075808904a63d920bdc17b1a3109460b881731cb645dc92641c7831200f40e38d1907660424128852b1a4a2c3407a4251843646e20e3c189014a0f6c084803d000e0f7c0e38e1707660944931837a84a3042401e80a507be071c0c48e170766001c12885cd06f7389c10d904c84a30bac17e8249035e05c40b6817313da2474015804f039a35ac0868bd0838f062408480a507b600f400382fd02e20bac0b6817322ee092432b83db24c605cc0b891770a26129424d84a104a249e472082170472042c54381c70e0a157c2d4916d07063db4219842084a3174c0b9817122ee0ecc0e382391b95071e2ad8b28831302941ed8109007a001c17e817105d605cc6628ce107be33748bb824919a2498c11c8cf107ea23dc59f40a5800e042401e84a502e205cc0528cc506f633448bb83ed19ba062493185350b9a15a40d78ce102e205cc2e2825107ee33241318cd5120a00ac0e3820f15bd0946670817302e245dc66e83ab18c624341e9418999c20eac01d817302de33c41fa852b10360624664873f0e7a03ac3a4876304a609441b7437b85d60bf40db8249014a33140848239000e00f428984a502e205b41bd8ccb084e15a42e6853524c616748d884dd00a206a48d08124884f33840b8817319e20fd459888491096411c8d8437b85d60bf40db8249198a042411c8007020e2bfa0e4cd2f01e906a611285628163144c0d440a5800e042401e8513094a0bf40b882eb093612840b980a507660ee42d48d191c2e1e248bb8d6d049249e410b82390162042c72081a98ad217340d4859c821705cc0b792fd04ee48546a440b1805e1c14352916d016204340dd40a5821200f40528d190436042a0bdc3f51a49042e02e810902e205cc0858d0922ee493468a80890d6a1adc3a486bf06de062426b8d252372044e1fb8b0d1a01042e02e80070a260bf417581b70066092404486b50d661adc3a491b30d7e495468a81891a4a15a42e6859d09ba3434933853320c23402052c109007a001c25282fd05d600bc08581b7042e05ec12480a507da385c931904d1c4d029605281090216085c17582fd036e0924213803d02da07244be8845164e03d4028837b1666116c0898d6c83930d8417582fd036e09240848007007a144c252817102da05cc0e4802b036213f43cc884301ea46842af884d0b3a1d7c09281128ebf085c0178dd71c96016c32a927f0843143c72241c985d60bf40db8249021200f40b6805106f20dfc4bd8b2b01ea0724089c217005e05cc0b7805d209a49fc04484d70d6a45b40dd80eb20c2044c6b28d7b03d61082213c17102e62024542880b15061e3c8d8410b821200f400384a505fa0bac24d84a1084e092493c821b00ba00bc289904d0112370c35985690b9a498c8d9859d236213740854427814a)))) (q (q (q (ReplayFast.packedGroup 6 0xf34680800f000a01346e98dd7075e00b46f3837b0a562c0469e4d0789360bcc33d867299eb1d4c0078005002a005c0038513079a331467a8d018ad2173429a850516cb2d942b48015002e1cae17585c10e562c3267ac1dd005a003c1bd8ced1a9235342258d5499db016c0ee80890d6617248d98243106e499c7204cc5801e00140268b7396e60ebc1dc8e3496e7385c1d98e1a96cb166c066859c8ea7058c007800500921d4c0079224967306bc025802a966f0fdc8dc4b3380ae03bc6a44b2982da05cc5944b31846e0342593c3e91c351296252816d093612840b99279164e385a595c16d02e635145938d38965300b401a80331be636bc593c3e9048e034241ac83523711d066c787411c1d2c3e9549220961b126c17982f90942178432a8670960734e49308dc296030fec8dc4aff8a5a090c0f2825b1a812a4e03b80f494fb376c12a8d4c879b001c1038a7d10c60f340c48a93043605746c74a93879a081c53e88630312001403c82130436373a431c04b10c529f61e68a7d19b208546684a7d8432086c6d74a23a60a373c6d7820d19b110860288420932b150491948638a3e091c0eb43cd879a01b442443cd879a2654021820714fa0f4421091fb00d601c421380f314450f36289820705d60be44318a7d07a20254035806f00e2109c0798a2323ea0f3415281d9090a191401b82151c25288e3558a23041e376c6e983ab25a129f6079800500de29f40b08d8b041e363a53ecdff041e377a511cdd7041e37da4cac06f109123de076800491e7096c1fd8865a53628b2431c00f00820012425c17102e613ec27e802a909303cc002477b893604b4250846d05e60bf41328dfb1a8237dc6e78e071c1e1dec12d844d17091aae25283ed000a01ac0388dfb1a8234446f98df707ee2192003c0071ca50726021812481ab1ac48d6400781aa001c0798d2081ab03546a98ced00ae07246df80331c06085c42480890d6a45b40058e730d5638f41fb91b90a5e39dc31a8e7a8d5707246df8ced1c06085c06a8d531092001c69082fd0d5601341b082f30dca378c132822504aa0f0c54846e582e205cc0d8807d00551aae0e48dbf1c4612941f580d51aa6001c690816d02e6212c67683b900ae1b94128823701a20124355484b85fa0bac0b681730082092c06846e5839208646df42518a2200fc37291ac8393001c690817102e606bc02582511bc6212c43191770056388c1b18e3d00d214cc70181c901da33b401a821120c107260038d2102e6012c0b888631c0606bc01583631c7a09446f182fd05e6354c13281c890c7218c6d188f71c05218e4318e3d109609446f1812d01aa354c4798e0291ef218c71e884b04a2378c039806d1aa633b41088bb891e70bf417980d307ee095403f8265011a2dd2431c07b00e2218a425c8f319da21261dc83bd1096388c7318da30f122122479c8f30752001c690804b00e238f41d58e2304463c4c063929c91e7001c690804b035e05c40b9917700560d8c71183ab1c790946128806f00f2218e6d1815d19d921260ab8d7684a3035410f817302e206bc0038d21009600ac1b18e3d1aa60fdc701882101e6086c67640d5800e03bc6904007909233b406a8d530146001c0398250909303546a980a31091035605180d519da218c1fb8e3d00e2001a431c8631bc6034c25280a307de0bf4175816d05e6093c701826504aa26545bc80a9160521961ef83ab011a318a431c0d519da028c037800681ab034c05180d490970ecc1de8e3d1d6e398a271c25b0a5a0fe48d34139835a1b1c2e481e503c2036427181390d3921260358006908b013c97c483b80ea03aa41bcdfb1cae090c6ed48359bf60fd46fb480b8276182c6d3478f8ebe1dee1fc83f71c811c6e03e8fec8dfb1bf438d475f894a126c2508d4d22e60fd46a445b187ee2a52210c17102da48221cac3b3209909460ae8da2831300140078cd90312332403a82eb05fa0e54127805519da331411e82510b623314676823d094a33941f783e11669094666a8cd905fa0bcc678826704ae094410384dc872b00140c48cc900ee01d466a807319b20bf4179842119e2099c12b8b3707291086002818908423322395cfe90255195e66a8cd905fa0bcc678826704ae23dc5b244218a6a108226ec2572436090a213c513003a007c17c84a10a6a2ce2210c5cd0ad203942e24395999e3354670849b05e60be42508cf9059611b422682b916c10946789930514f9062606980f48213144c2b140a58c36118a002c0a5021215040038569094a00140d8870907da126c17981890d52144c2e68e470b35062600282210149042600280a505fa0bcc110853b14460802052c18905fa042400382f304ca0294423817b8ad248c2052c109084e0bcc17e826504a20bac1ca8249000a05b405284f7106a1e7411c80a91b6e218c90691b0814b029408482f305fa09941288395000a12940b881730e120fb426e817b075200ac252849b0942108437686568e1305c40b98361008e00aa26ec0a50212109c17982fd04ca09441758395049200142528171093612840b983ed02f600ac26e87090792195e32b8dd68e13129424d84a10dda4bdc32bc20924f11376048808f1521109e17982fd04ca09441ca80a5000a042468c8d0d1a0234241048255084d116e33b865c884f0d8c0b881730842) (ReplayFast.packedGroup 6 0x202c5474297811214ec00385cd00620f348c682968113001c2e685d300620f340448005231a0db4128c37b04a237dc6fd8e071b9e37cc6a0806907561db2128c25100090e9e0b88173101a203c015436d99fa001417e82f301da088413582008113001c2e68031079a0bf41798089231a0a5c037807519b233846728cf119ba3324135878f075609645ba429784a203cc66c425181e6044e6708ce519e2337466a83ab0895022600385cd05e6126c2e9867300620f340c4806b00de0224355884705e601bc17e806b04ca01b40458a9d0c7a05bc17982fd04ca283417582f905820d6c3b98a8f0912202c54b4089803a003c00f82f9094247d491c92f10c7a1782018c031011216a4003803101120ea40408b73231a1e2400280f500e6044c1d9836c83cb0fec71a4089810202245498004821705746cf408981de001c1b183a70dca0bf417982650ea600c41d4926d06c60e9c37285e7108e0bcc17e826500620ea4003918d05f24c2c294930902a60b2c27f83b91a8a364c71683f900af0ae45af40318062179c1d383cd000e042c02b82510e5636dc01982971c8202240f28e16811306c41e6800702e205b40b9836107d200ac068805500ea08dc0448d490d6e0964635429780ae00c4003810b04a21cac6db853b03620e9c28983cd0ad217340f28e1706c20fa439641e596660792128c03100ae042c1d38007079a05b40b98dd700b609440db8247094a034401a83db01121ad435987490b920dbc8e6850d052d094602b80311bae016c2f3810b000e0f346db803301121acc2e482431c8215a42e6853501de0bf417991aa83cb00cc04486b50e9205b40b982511662495202bc10b01de0d8c1d386e503ca016c02b8d3c83cb0bcc1b183a70dca0bf413285e702e605c40f2802b035e212c0858007249214e41e6922b0d7d0796085800724920d8c1d386e50bce0f3417e816d05e605cc02a807b00ee09943a988470d7e091c06883db106a00d404486b50d661d242e4836f1042135c31f81e51bdd20d60ae8d92904300d41b784d70a1a07946f547538a7248fa35fc7530d7e386c41b80351f211d4e0b681731b86389c0198251011208dc35a80d10e9249a235fc16d02e61d4c11b80d107b6208412186f30dee1afc8f7840b01120fe401a8d44904336b46e98033232249523a9c4dd1b5a09446e9410b8102001454983cd0bce00c400287530216015400e801f000e144c0408d19005e022435985c901ea01d46eb82431c8215a42e685350e591d4e71a807b09ff05746cd410b87b600140408a93000a015401885e7079a001c68c86b9005e022435986b70b921afc02a8e410486102c6eb80750f1d00c6085802f006213fc9268d030f124bfa27fc007074e042c01980350006179c28983cd09fe080c6d9836107d203bc5958bb907ee3e946d68dc3036214ec2b485cd0e5b17042cd87530a0913fe00383a7021600d42f383cd02da05cc123872b01a20fa45938dd3177203bc6a2410b82161cb402e838d0bce0e9c1e6800709fe1cac07780890d6646cc58188210ebe1e3c9308e56904301741e680890d6a1d24003816d02e646e4684852b046e03441ed83e924aa389a395c21f10c513fe0778741071a46e43af878f19da376a085c72d000e144c2b485cd0216166c063859c821714d400385cd0ad21cb402e85e7074e144c1e682fd02da0bcc0b984ff0a02022435a87490b8a094c077826523821cac0688f1b07b6042c92a836f1a72080c26b8b3682170d841e680070a2615a429a8501071a386c08588dd0ac22082395c05d079a022435b87070bce08dc13b4501803e472a27fc5350b9a15a427f85010e551d4e2b482eb161a19ac09547418a5614cc6f3472d80ba0f3404486b30b92001404080070d7203d403a8073106e41448d985c900ba379c6d28533161d1ae600e801f0a2615a42e685350a0a170424d82f305f2128430986710c7e17822f3c3cd000e1ae46fb87531bf62bf441a8e070bce001458087408bcf001c41a8e070a6a1cb42e685690d7237dc3a983cd09360bcc8c68df30bce37fc2e0863d0c8a19c241ac00715fa1ae46fb8753079a14ac41a4afd805e2ca468847419c1e14bc02e808923721acc1fb91b31a8201cc3a0472d962e37ec00386b91bee1d4c04083cd1bfe0f4c57e8d11005e41343968e071c1e2c062e685351fd2384a57ec007074e1ae46fb875300ba0f340b6817316520fa40688237048e36bc044872d0d6a383c8b691ad0a1e18dc70545e7806a01742f380888ea70ecc6fd46b98d721d4c6ff83bd1bf51d4e35c83a90ea601ec6c783a70a7205c40b681571ad20494242839e8d731d4c03b8d4106c60e9c3728dcf00b60f340038afd1bfe0f1c2138e07223e2bfc68886f716521ae257ec75300f62d923a9c363074e1b941e6800702e205cc002802b165249246f9875315fa37fc5808b6582be363a598c3db16612c066ff8df3035e36bc28880051e0a037c6b44afd9b9e0bcc17c91851d6e0f1c70782cb1b1e0ae444f4753877237ea1d3c00f000a01241d3800f000a01241e6875316ca33146808afd02c6003c0028049005a35ec699852b1601342635a86b322da46cc1c984d70a5646b46e14d01801e33d6077800496cb33d429d800f000a005c00385130ad217345b291c099eb33d43a9800f000a005400b80070a26)) (q (ReplayFast.packedGroup 6 0xa9a6a8d12f257d2cce1a68b329a9b187430648218b162082415c2df1055114623984509a93188c0a382c49a8b033c68f4d29850233c489c864d1a5105de08381769a830b7c16a8ab89a7b18bc33a4d398bf234d634492d29a5f08741324d2d8b1e1a242f34177814605da694c28122720d1432788468aff15fc9074d258e6a0a9a690c6090b4e19a268fc1c504992cce2df85bd1665346e2fe81cb054d34662c8824c884f468c2d984269a2b44ec0954d118ae6195412081b7054534362c691509a13199477d8182966f06d459b4d01a57e45a40c24cfd8c9e08b41814cf18636073c2fe82a299db19fc8ee4ce582e20a0c3ac4ce18236032a66ec37525c5336603c820099ab045408d802a99a30c748e94ccb86360bdc14c8248999344c48cd8ca2998b13a48f6443185ee0ba417e843098d70bdc17482a29773308409a8a48970b0a142f04b8385460a9402781d696e70a142f7918e96cb12dc25d89e09673186c82c4b37850600aa599c31b0eb24514142850496630dd4595c90d08752a4e8cd8337257918b63168a9281d307b40748268964f099c593826a8863451421883029653012c7894b2780ea1aa258bc28506052c3e3ae86e6961b0c0c8a2822d0a092c0e0e7824c960301341c54aff8042054257ec37507d52a7608f817c952f16fc2824a938c4e1412547c4130875212e247884a94fb0c84067824e94cf16f49074a2d868e0c0a4cac13b0305243624e83ea91ef0c6c08f8869819e05f2433c48f023e212e1ba8442908f141441a81f9058520de140877a906b185c310850481b70a0406d48218636073c114824a901f16d42dc850490170eac7f0472980d21ca2033c53300cd1cae2ff872a8ef70c6c8fb477980c249ca3bbc3352031179e18f85e68ee701a4940476d87f614ac12c85670b590db6290836c8e6b014c39a469386321a4a3a9c3cf25391d0603e87788e5b014c8ed472b8502474a332c33b0cc91be60f591d68dcb185c31092f08d7f12fc1a486708d7317fc21f46b78b7619fc8d146b5a326060a359c13503051aae23a84cc8caf0d1473c460d898e0d3c33845e78bf2196a2d8c2f705ce0714125409b84ce09ac04d91528b530c6c83282a28a530bc41728591049d13fe02891d9251d138e2cc9150894b0d342dd866e889318649214427869e131c8d186710b6e490a1e6c34f25190f1e1f284a6874f146c2734181a2ce06021b6c0510df106261e7860c822701bc110876681bf01b48bc406780ce480c7b1408982e205cc59c40578bee1972018c07301d5001e00382fd05e600c402b80890312336467481131992339406f8ce10a72492466e83b706da33541328255078e0e9c5ba43c787f248fc67843a78062022466c811319920db466a825505e60bf413280df19c20d8c02b800702e20be40b9816f078e0e9c0d7802b00f60e6c66782c110c90e9e01880570112037c670800705e6044c17e836d04ca33646648cd504aa0f1c1e6816f074e01ec1cd8ccf145a04d45c243a785e60bf41328225074d0f1e66c8cc919aa095417982fd04ca06249248cdd19d212840248ccb087a10945c1436d80ae00c40448ce919ca062400380df19c2492466e83b706c60f34372872b009233447828cca81bf02240188ce50226332402b8ce919b206241e6800702e2126c250817302de0e341fb83b1177233540d8872b19a2037c66e8361009a46340158079199e11942248a6715c6157c0f881ed06da4a6a06fcce919ca0ec41c6849b09420da4288803f07a63c1466580df199e119494b436d84a6096412a8cf1132a3352089c03102260226044829780d623da044c2f305fa015c424806f04ca022c03883cd011238e46ff8d511bbe09542d88e4e81130224424806f011601b4038849b0942015c23282f305fa09941d483cd000e054c8c6836d1c6a0a5c6cd8449152d0db602a83cd000e0ec46a48d191bae025c35c84e31c81054e0a98e391c6a0edc70b415382a6387c1d88e1a82a70eb41d58e4e8113015c1e6884905fa126c17984a102de01c4046806f00da022c132846515224a946c78d8b04aa34d202bc057011201c442440b1818e166a02bc057078e022202bc0310312022400382f305f23adc667805719a21cac1238cd501620b04158865680af00c40c480ef0062001c0448ce51d6e333c66c818906c60bf417982f919920db40588cf104d60fe412c86ed02a601f467c82cb00ae33521b6ceb7199e017c003918d19ba00fc2888363079a08dc05f91ad0dca1b8c66a85c924e6090c2988cf119f2109c8c2429794fa37ea089c0ef03110226018808907a22432044c0070a2600c404481130a76158c110890c822702240038513022614d435c80b10ac60014123825181e60892089c089000e144c01883cd05fa126c17982f90942099c14b8251022601ac03688470116042429b8675058611b41b6411380620f340038189231a044a1bdc03f0a2246b2128c007000a463401883cd04a10a5e17e82f304ce0be42508cd91bee381c6e78741052e00141bd80411a82212c3bb83fb04b6158c433886924510a5e6fb80691c0e05bc035806d1a822bfc6c783fb04b61bdc9518a2c811300c41e6800705fa126c17982f90942174c2e68673011214ec29b854d04ce0a5c002818900d601b423682cb06da211c3bd8d8e86db05bc5068a9d152e) (ReplayFast.packedGroup 6 0x2a342d48aaca61f2ba423b843b08222bba985c5590c6e144c31d93030aa62bea984c31325560d6a983d20109a94c1682983ad20894c0e18c865aa6031a2c9695135890244d297fc68d25814ae62fc92b8a50f1634907527f86321a4468652158d1a4852914c34d0cdd0e7e29c839e8efb1df4266520f8d12464a848c581241d18062c986010cc141b603a930c830f0cec0c348678bfe219a533c23114cd2d962568b648e570ce4848441b863a1caa17ec28b08350bae17e80070ae60bac127409b9d6e026a09cc05f02711cbe1d5872e89b304b426c50218aa248a27bcd27f250d3dce3118462991317fc83092e909ca40842214a2994523dcc7c682571ef128a66448a2920d94bf617282c4a5f703041c440198032003c06852f99da6083483552f7895e12ac4b54435886a0faa219c43305494bd619686b2a5c701e48ea4a2180f60e921f4c3e914414b4625584a915b54af624e843ea5730c7c33052ab85de0b9415140ff81fe0492954c209042e3b12951c1af25454a9625684ab15c12a7618e8a9ca4e710549394155882a0552516c16f14592c3e32082a48af32c3c2bc52a38366092a701c4ab095230c25bdc4ab09522dea184c3091c054a762b980069e8308ec11c8f40a537145428c82a2a52f145c1c44c4d895a12a4626528fa26638f24eec4af095612a44ee528d89564a2e25488fa8be70c7c2f98660a50f40cc836820d1da94a0618e8b37054a0a8c0d78cd4a4ff49fc76382091d7149fe10b82112049492e0d7924aa4f30304015527385064a1a1b8c51f06e149a630382a293cb12b425784ab13c9498e39a843d053e10ea586c31b1619495e40682711011495625684af095227da926c2e50ce9492e0d88224960314741c14a218a3a2c02505ca0b1441189e1a4862723bd4926183830506122622923c64b0502492a858c07300ea36ea845c4ad09562992794c4ad095630e2644c25904aa422a514c25b216128865098a2904de288250ecf29047e40ca506c4ad095612a46444a0b943a28341388a0a943b09cc13a8a1ca4873b540b18fbaa47f1c542664aff80322bfa2fdc5ed0bf5074e39a92bb03a60fca91cc2dd15e948ce13e830a977329c45dc514d8a264532918c1eb2446195a102c079040934561a7816d0c960c948a28d14a45706d4013801d029a0b2a913c29305223efa912c291207521a619088689cf305f48118248866b0cd473c51d3821a474a684c3451a114876311814ca4370c6419e91caa42b0c6402b521384b641ca2efc5430bbd482636c830b844e0c2c1714a7d8b2229f26e1c34503d60cec37c8dc3058547f631184850c8d3da665f8f691695138e19184e2a3ef0c8c18151f58a3e166a8f7c09f07b146fe30d91bea3db187433a51e9894e0f9c22051df85120b0a20dc41b0bc1476e27b84fd0b81340689887871a01474e08889f2a3971a341ad51bf890a47e28dcc58d0cb146161af9184a363164c2fa86589a7b0d2469e40ada2a219742c08593015946ae29c8504a34f0b9c16251938bee19628c8c6771a9937be1a38dee9ce70bdc739518580d247a43b95177868a07ac8bb86df0f1a199495f86090b4e4b228bbc33b1fd2060c069812d22ee195a896c33d0d061874896517785ee1be28b4c1f704c90aee15d8264a2cf0a1c18151578a3207628a9c289223f17b48e74d09a2621e1c68482f71a01446e28c824c9a030cec68049958666265230cc6190ac543860298774a0cb0cfc1ad45fb8bf61412830c36706c210ea82cc04b00920a82120c30504812a5e2de8a96a09b003c0925047863e383c3304e7ba34a39ea81ec2a5009e0a8a80fce0f0cb5406619d81829fdb0c7c30286609fd30cec0c24fe186fe048421e43f187e212742204fa5808e0fca6a0cd4117f60b5c5614f698aee324205dc22f01764a22538c137026629c27b2c5a701a609a278dc37508793bee0a192aa8237046c0e8c1d1054d39ce3358e729d6f06cc0d882669c4f0c7454e811f1c4d39fe95f833b21c139ee1508e1f03ad35466a8919c83df07bc1344e798c1619a273bc2810bfa17bc42346118c9e1842739c2610585399e208848306ea10ea731c143027a00aa72dce4700f2099258bc64d162d394e024804b054d391e13582650a821aa2722c31f0bf2116a68ac16d256a34542b491a29c8317e433b92d299c30c7467044198832129a71ec30506a933463028cd09c6b06bc0da82a29a930d1c6a44e2d8bfe3342709c5ff1c25389e70f911b0541342619d91310f0e3422711c3492571387e15085230549386e1a382c2945b0a045164e1788e61ad2709c11f1bf5383e151851f1705382e3c686689c0f16343304e03865e0d526fdc485226937de26281909be718741624def898a051c0c84deb86861a1c1ad4de78b6e19ba2bfc5b30afd378e24f843c9bbf131c89d4ddb80d601bc1324d158c9218348d184c70a7a34526ebd03d06b5374e27a84fb0b8135de18d81cd1aed373e00b80290249372e19d8281058636ec6e1c609025a477a6dfc4170c2a17bc5c2473b86761cec95f4dbb85020b026dcc06d029536de6e8821319b536ce36f878d0cc936be19d877702761cea6d2c2990605368e76682192055366e80b8d9382ba3be26c7c2810c3a0b0a6bdc06d02a135de020824883ff4a0c0ff866e9ad309ac13285411aab01bc3544d538086))) (q (q (ReplayFast.packedGroup 6 0x131425e90170e6e0ac423c86f105c245b41a88353034e05e47a344e1885e1d4c1b091d9078e0f9c1ea91151e8e09342828b2b10a9063e31e863b0e1a175c3a980a90752011c1c4841f0a0e088c379855d040e18dc1d890fd1d7e414c149850f158a1b8c37485c90ee217a42708f63201e063c22f876f1bf5063e1d890fd031e059c7e7418f8752414c149850f158a175c0238389083e063c3b74ac5837a0d4c11d8f3d231a43e20c7c6e30dd217243b885e909c23d8c3bc900f1f0e063c8f9476f8752175c0238389085e414c38791d909aa0f1c1f390f9049a08ec59f840516951c3e72f8e4b076239b2386c63b0c7a0ea41d18ac5031205846c944798e1e1c343b785c908f12b168099017077a062475746f386c20ea405486370a6e18f431d82ed0c9a193c7378e891cc214141de83b1035e06c471a8cff1c9a37346f8827f07460a4c3118dab056221da361c0390472029c36086c309ae1bac1a946c18ef2029c36086f28a0f18ec31e8507158a01440238f088baf3dbc7ed85d721e93f6e1da83bd21dd3dbe77c8ef107623ba2784cf091df2059c74f4f0982d2058c7ed4ac58a0e003c29b83a90c7a18ec8b58a8d951a2b126d1cda31dc23be41db8ef09b47368c1de83bb21a9368e86f83b9220d141e31d863d0a0e368c1d48f0926263be2784c3a90c7618f42838da302d218ec98b4dbb82c23aba6d1cda307620ed47784da39df2175e1d991068a0f18f431d85070bae2a3654690df0756441a546c38d07622a32639c0c507e5175e283863d0c76175c562d0c921ea0edc54645d78a6e0ea49034507815214dc1d4856306c20e1c56280f30bae31cc28345d7815214dc31d859107de175412683d5035e368a283c63b0c6e43f405485370ac60e1c1c483611e4236ec28382930a1e3cf401c841f00161ba43b885e90bae025400e850125e23bfe1ea83ee9dcf204c40a82cd10213afe0c490a49baf082c8394dbb8312414a562c0f315892cae11b823f1e42418a562c63b0c7a14dc05483a90ac60e1c5628f4706c242cc6dd8dd7211e01a459585cd0b22445c79084dd0472418a595c63b0c7a42cc8838f47075202a41c383610a6e158c1f791150baa125c1ea823d09aa2caa6ebc1b100de35547b786170dca203c2ea4dbb9cda39bc1078215211e3d848314b2b815214dc5958a87103e09346d1c44922ae3c342e54b2b880a0e3c57688290c2a1412562c3a907620b2431d8abb82c2404a546d0d5075a43ba2d4c161201111e62f484e11ec507068e381c0883b0e3c6224309865e449c18440a9815215642a98557083a2b4c16f8c2a883b16a431d863d0c6e155c28c85530a2e1564054841d21be11e454682df1bae11c46284a8d8c7618f431b85190aa6145c2ac80a90aae16a420e90df08f2188c546847d1bad2a361698ebe88f32b1423c8aef0c460b5455d447988e24c3a20ec5190c6e16a4153863b0aae145c2ac841d08f22a341d683bb08462cac7738ebd1b46082c31184591d952cae8fd806f00e24204105904e951b4c6423cc41d0c7618f42ab847d08f24c5477c44798ab2154c0548ac50c6e14642d492ab054e155c02182d51b763afa20ec5590a2e154c31b863d083a0eb4987863b0c7a18dc2ab85190aa6145c2ac80a90b52375c1698ebf0c7618f431b85570a3216a43118281054611e45958507842a429220ec63b0c7a18dc2ab85190aa6144c28b85590152196420e85a91bae141c16a8ebf050233c416f8a8d222a15dc8a74ebf85be2aea6ebd2ab158a312c974808705ae2ff43118c5108ee3be46ddc09500da01bc6dd4c7380e202522d4c5530ab202a42d48bb5165f0b7c55645a985ba16a2595c5170a32418c8229305077609fc75f45a98ab2154c05482db158911e617282e707461d04160441d815215642a98c5d05be2bea054c5590a2e144c2a985190aae18dc31e863b0b52107498180a926120b745e040a9a606069465f80a919624c9c23f8b2a81534c0c0d28cbf08f202a4595c0871d72085476a40a9a606069465f84792606107c6eb8b4f2612067c079931f17d628140938c93022202a4784441d8b52146431e863b083a2cac23e930a965718ec31e86370aae14642a985130a2e16a4813841d1656375c5978577263e319a595d311263a108c77f821920d1107681385a90a2e144c2a985190aae18dc31e863b083a4c446eb8b2b264631cc983847f19592cae6eb9303165612b40d28f68a63b4c747704da39b46082c75f4da39b463b843a083ad1dd110762d485590a2e154c28c85570c6e18f431d932705ae0b7460e8bd905021072993c4430086025400d8043033e4c240915325893a10ea991cb410aee321a813c5a90ab2145c28985530a32155c31b863d0c76409a990c4bd22c148e621d9067892a1352813d067034a0b749848ec917922efc203847f21fd3b2691c8be49d77409c75d820b1d91409e10c8213204d419e8338efd263f03cc1f9531d8432411298dc06f0401419e10c9066a633146431e863b26154c4683182191df14c2e8318215216516a62ac85170a26154c28c85570c6e18f431d930b0b524c1c988504d803641326ebc3151bad4c5e0b08ee907463aba98ac3af2627057487a83a3202d4c462a98559261612b457a514fa0c6446401f800b229e0dca2d4c1a515a62bd423f8adf222a418c88c85770526) (ReplayFast.packedGroup 6 0x1ac1628acf03222acc520860b1b51347626c821f198e218c68e8cee9af3136410f83dd1a7f123c564481b843e209c8118ccd083e23cc26c8e5d0a1a206c6738d1d80ba00d48f84ccd904e333468e8d3e9ab3193c3248cfb99f6166a40ec81d0e1934fe10f90231cba0e3426c8d431a7e0f4a6a1cacd0846394469fc6451cc13476666882711e6206e40d821f009e0bfc1768f1301e6093a40dc21f0c9e1924431851f0b3634746fe881b1cb2173c730481b89b2206c0788d4e99f7174c7304ccd843e209c81188f30c9e192466683dd07be146467d8d0510c6166c69bc5d31a61341628c84d9043e193c32681af1cea381468285050a7614d46f2844b1ce1341640c882307a2108c7324cfb809e087c789851909b2193c32681af198e218c677803520a239c429a85050052030c0924cc78a3213643278649198e348c01a859b0b9a41446934ccd91e6087c56d821f11e619242598ae0904f23cc6b88cfb104e35d466686411b0d33366b8821f0c9e193417682fb035e0a940ec8017008a012c2828ccd1a0a0e5429a8d7c99f7087c176864905f6127c28f85231c3e35e46c0844107ba2b6c57085e51549209e26c821f035e1464237838d0c9e193424c849f19f6118c6c18447104e1c345674cfb88de378c327864d0a6e1414411863708463602675c4471bd931ee56a8acd0bca2a8a59fc2c3042646ba599c213246d2b166f882111c291dbe63685ab18f51c362a7850489b313642af83a90e1a0a3c3b748f3843e128c1f6886307d51c3626c855f0e1a1dbe38786450edd1c3638684d90abe1e24430c86119c638dc1de8e3a90c3218467383b119d521861d983b51ca11c3626c855f043e127c37990e124e21c3a379c2ed05f617fc15244d990c201ac2af806d00de007c32782ff0c9a0bd417d81af04ca23cc45084d91c6e352c6ec8d991bf2095428c863d0a0a0b2c724853505721c3472144d990c2157c479806d00de01ac00f821f0c9e19340d78f210a3208dc28288a105ea0bfc132849903220bec24f82c10de60eac6ca8df50c7a14d423684d891e721842af83a9043e1cd42f4917105ea0bfc035806f04ca01b4176864b2226171c5628e371a9637646fc8e4307f223ca562c2f505fe09944328d8d1b22367469b83f711e709545c3486589320bd417f82650c96171c0c882fb093e21946a18dd11c1214dc165846d11e5219632585c710ca377469f8de907ee09645c348658932192c2e382f5032221946a78d5704ae0fd45c348658c96171c24c82f505f6127c12a8ac51cb214dc1fb82cb08da2192562c25507f6083c54a44d9958a34fc26c8d58958b2b146f68de9089a0ad412c8b60958b23cc74184d9841e113426c486187522182379cdfd1bba1bcc29a820f09ba396255dc1ad230922864508abb1c760eac7284abb876e0eb471b48a19c3238741d88e208ee3087c3b84861843e3d2a3b8c0711e95157e0d785191655087e10f855e8a8b19343258545057e18ca2afc551035e1464595855f0446193c32685e90a0a1dc470c803510c21c3c3228e4c90c3081c430863b1c9921866ec805b1c923e4491b477189320bd432582fb093e1dc41d78abb058621842b088f111420acc3058df111c6191423148619bda384417f82f50aba158456282671d06095c4304abb8ee20ebc24f863b0c6e18f42b0843b11c239bc2118e888ee31dc4717863b1c651dc66ea8207246e1bdc39992411c421914719455f844606bc28c85510bd2337c595864f0c9a14142af8cfb0c7633fa2afccdb19ae193c17a864b05f6182415982c31666228455d855f0ee12cce1b4870f0c8a33fa595c64f0c9a0d8c8d54ac58c96374a55dc2ff05ea169c12b826724a510ce219828e8ee31704679476f9c9a1cde71983af19fd1c3e3878ceb1c760ebc710470f8e1e337c1da8e188e1f0eb41dd8ce28dd3193c32586e88e1b0fe45af403d8c9e0bfc17a864b0a7a00f42e546f39bba01a471b46e98a7e172a2f4c64f0c9a06bc1b085250a09175e29982090ef21ac41bd45a9847646b2297c23b1e39141e34b906489c3108c28685e888f3111c297860e80030eac1ee8509072600041b7442f8a6a17442b142e18672466c2d586df1c150aee17b82ba848716442ea41e18c962cca0dec0a90a6e158a0c7c31f2561019e1058066813301b48fd40658c7618f404c83a900ca0e8c54640658c7618f431b85070132019455d910680cb081c1d48da3151a088c11083a3031e06f486f911920c642cc80b803f0562019400586e30b92090c0f0911704aa3f947c741bd876e16a20c7d07b076e423a04cc5070c7a18ec0c78099037a423a04cc2e1076202642eb8221210502660c483bd01323b32170d089037b088404c85d6831f1bcc1b085070aba081c1d480a90c6e14dc31e863b0e1a175c02382230ea60e24387818f220e444410190ef215a143c0de842f02c2404c170861508be47641e383e707aa442c126850504762152170c0df055a4884378916d06a603cc7a141bda20e059c7ec418f8c7618f4386870f0bae02a41d480470712141c11186f3040e18dc0c7911921ea418c85982930a1e06f437185c924421cdc156901705c210fc6fd84151af50b8617080de837b06f41a9823b1e8e463488a42e18c7618f431b91190446418c28782932166107c2ae8207015214dc30a84e108be)) (q (ReplayFast.packedGroup 6 0x87e203840518fd00d611d82152359000601a821f1ca200042f4849905ea0bec24f855f0a6e14ec23182c302c2059c6ce81691ae2037c67344338c3e118a10fc21f0002438417682fb07961e2421944d9957e0b5455a444b8d2a1352212ce431d06111c73443c59bf238442238e00806b109400083cf084a0f1401a80010bd2087c870873500a6136417a82fb22e20a3c2258e3f0b2214dc29d8e49058637641598c0688970bfc17686f301320254035806f2226219400186e91b1a36441078aca878b00041e28770884b1094225855f19c5112e00085e90a76109410f80010e6a08dc2f4855f1bf2376429a821b00b613747214425800217a429d8035000217a426c821f0a4e109470288630a6a344c7048db70729109626c80010bd2149c29a842504361432212c0350002149410f873509b2193c32681af0422112c738842522e21644569452785fe0bd466d8cd70a6a099c67983f504ae2dd42a58b868a1b00d410f8de51bd2218c1ca8d0e8147028c39a4035843e000439a857305fe0bb412780350bd2149c26c855f0a6a14ec28680c70ea51ba61fb83f51aad15d66348c6f180236bc52d450d99c6336c6798cd70ace0fd412b923b239100d62b98035043e000439a82ff05da093c2f4854b0147031c8b84035806a087c0008735046e17a42af8499093e14d429b853b08c6028c286836f1c0237e470883f5088e327a286c499093e118c6ec8de107ea33ac64f436f80b6084426e40a38932127c2318e091c863a0c7348de90422111c57740358002028c2b9821f0e6a128c24780351fdd028e2b98001043e1cd42519171006b031c1f740018abe14340008e19006a020405188f309b2193c32681af0a3215d471f850907ba0dbc392875d0dd208dc9278e430a6a141446d8e4d0c8a0f4a374c0011c32028c2ba8e3f07ba143401a84d90a120dbc39085c90a32087c327864d035e3c4c00b85050a6e14ec7248b331bb1143605188f30002136432782ff0c9a0bb40d785190abe38646718f210aea38fc12783dd0dd2390c28680ed0a451ba6327864d0a6a141448285d11c9915d6000855f11e615d42e98e4c8a470fe46a5442984a61ba2207c2f505f614dc29d8e49167e3762205c1691cdd028e000855f1c6d000600088f30a32356428c80010146193c32681af0816141429d8ddd041e37f2205c21f002e3c4c000840b01460bfc176824f1bfa087c00f82ff05ea086c1078ce71bba03b4135930c8817000420585d11cc1102e32785350c961702000c429014623cc26c821f0c9e193432581af0a46146429a8505002e3c4c20585c105fe0bb42e8824f0e5e0f7470a80011ab6103c56280ed19fd1cbe2e88e7c8817193c32485cd0b35000e32782ff05ea192c2e085c70a820992000c50900c60fdc205872f0e7e1cf4001875b0e9246cc363800101ba137c137857a8e1b018c1fb880a8a47148c38687651ce2174c74247658a46028c3b28cf3043638223b2c42907ba15cc29188f309b2193c17f864d05da06bc28c8f210a1a0fdc3b28d568e1b148c21488f309b2193c32681af0aea39c41ee8519120a1c34633476581da093a291c8f30a4610a22bac64f0c9247d2291c3f509b2193c32681af0a32148c28288dd0ab62472291c51907ea193c324853b0a46166c3b282ff05ea099c2ba476587ba31fa2bacde51c0a095c5c345238a76146426c864f05fe193417a81af0a9614341ee83df0a463794702826704ae2dd2291c21f10c634da214c8f30c9e192428c84291c4a166c2e98e32885338743b28e2907ea1d94714852b0852146470e88f309b2193c32681af0a1a148c1f087691a2e1ccc1c9805d0ae91d9621485730a32087c32782ff0c9a0bb40d785350a0a005c0eb824f043e103c6ea80a31bea08442bac0ed19bd148e28c88f309b2087c327864d035e14346fa85230a4e14d429d8e291baa159c91a45238c9e193432485050a02248448e85751c661744714852b0b5a094c12b930d1ba9143663f8c6311ea152c28244298a32387426c8d4707ee143439884291be91436031864f0c9a192c8e4839324c237542938e29238217042ad88dc8853193c32587650eda38a429a85c10ba238ca051c0a309b2087c0d7851908523874327864d1032141429a8e2907ea2b2a214c519043e193c32681af084b156c417870c814723cc26c821f0c9e19340d780a30a3210941ee881d1591109628c881b09b2087c0d784250c86059c7284425820e193c326849f088239746a184291045028e479864f0c92028c72a851f19f5028e40d810711e6136410f864f0c9a06bc2868de30146148c4138425159a208e411870c904f193c32686491cca166c2a4855b10321412051c81b020e14346f188f3071a136410f80a3198e10a4566882307a625ac682450d903623cc26c821f104e190c0518cc70a1a10a4566882312d6341468e496b8c9e193432481af0a3e14142a5859a8147041c10f82ed01460f7c0be8adb021e25aa413c8f309b2087c69f821f09b2290420188269483123c2468ad0904f123c565481b91e6136410f849f104e408c666843b103629041ef8d3e9483206c10f88272046127c666843b11e62902663c21f1cea218c6954a41883e087c811838d1af229046638d1d10c6143473a4a4189b2087c24c82f50c960bec24f83d11ed62b5c8fd863d08da) (q (ReplayFast.packedGroup 6 0x171445f88db120a1cbc2d3928d065e199c3c68715099a11bc40c48bf92d6067c45f48db8e5e24dc46d88f5080e237246dc403080a236a49bc55b0b89244678183df1f3124162e28a930e5e12ac48848e786263f8a457c23b1e4520162578a8c8e93034c73f472f895e17143b687d1151917161b283610b8a1d9439783ed018a1cfe25787d68e5f17143b2872f0e9117166e9873f100a17143eb4805a5be4a7439245c58b8a374c4578905100a239c246873f06c224ac6e7810f06d635ac3924805900a1cfc014801f0916121c6e7892b029a24dc08781351aba1c92457c9411ba5225639f80a4905f030c0be47499ba602943a485c48f0300041254769863e4aba35dc67d0632296a052c0a50ec917163668765014a374a27ac029002e0d841b38dcf09ca048a11ac1631f3902964a08b75014a225454984fb09ea00a400f83490c3a08d4136866f029a17149668769105d08d654986771299029644a84cb014a0c740d340a5912a2a4c59f88af0c9613ec27a84ed0052007c00b802506921874411917f0502053405284850c820a9415186bb0f0208d49234b3f912a30041a48b3e980300a400f826d029a208c5bac895167f2a4c4574aef9c82069a457c8cf05aa22ba4a6c4ad129922561a1868314822a4c0cf87d70d060d0c1ad83190052007c136814d15a612ec44a4adb8d060d0c5204ad38686187416282e7158b1a0c7f149458642251255fc4af09521f12553c67709c52a4e55384af15252a9e3e88aa7064a22ca553c67f0fa212ac459805725152a4e256896b0eda1f72546c4ad0fb925060b7894092431efc25d892091ab0d3c13648bf895a12ac46a876d117d22ce25684ab1215225645982d11129296e1a1835a94830c4c1ad496b895e12ac3dd49458186450a4a0c64b1bbd23262c792ee9057163497747658eca2324415855d1281247613888f1844e22ae06b8a928fa30d941b080c507d91d963b287d09113031454e47f58b1e4b023b2c765128a0c6447888890fea0d6c19e82d111551d96328876491f70c641ad48f191e20c4c0ba8029002e04943fa876510ca23ce177835a91e312ec90a894491db03140be48e386c20d9c21e48e1864a05f23e8c19f0fa1223e189929290cb17e418f82a490470a041a48df2903740dc81482111d791fd634687648f9719240b6913a8f530cf416045d9838a0a9a0a9c153091617623d2c7a90fc61ddc3e54235838a07ac11a47218692363a366c7210ab61b323b6c36506c24b3a0ecc22303b11c860e0801f06ca0d841b387210c921a2c40c818f0eda129c25e81a503421fd42b092dd01e60fb440d87af0f4a0b643cb481b896a12e447d47f591c212d43da476d893613523b5d0e92202443492890868ed3233c16c888e8eb712fc33d84d48e7f05b43924721929a12ec0d087d68d9b07041b18029003e239c34281a10f6a12ec476868f09aa12f426088e30fea053409a900f0e7e404a361c4bd08c51a1634286b1897e13522ecc8ed09761ed2232c4bd08c915e6851902f047e3c9223cc33f236d07063588721075213d427683610d8607042bc83b10d9a158c31f8207044218ec868907721a6176403484788d9b1b0c3588579076207041b08721212e17442e990cf219a03c40798f7f1e62018c3b683fb04b2025c3b586cd01b915e60e086c30e420ea427a84ed06c60d843b485630c7e088c110863b218a15e43ad90748ed3070439086c306c20d8c2e990c10ba2430c85e80f101e63df479783f307f21da20e0c6b10e420ea400f8017075a0edc0e080948ecb12ec4a245a98a1616a2361c36306c22a32358c3610e42208c36182210d6241e411185791036081c3b290de8d630d8436188230e42088c2bc8221040e0d8c1d5803f210a01a454680650c7e441488186b123991b0e1b1872110461b0c110907e904f03cc79c46c386c60d8485f88272092208c103872121ca428407986c307be3ce2413c82304461c82411c7210752007c00b8094903b083c842481ba14e0eac84c457986c60d843c282028a1308e47a240358a1200fc11d8579006920662fb90608ee30c4c6f547218e421dc2405d203072d029626180a48ee30d8c1b087711dba3b941d58eea8ee30d8c1b0877107660ee485f477186c60d8486583af21c91cfe26088f111ba1fd41fb83f51cfd054e3b8836306ca0d9c0a9874909a6133c1d58e4b1c9a129a0a9c36306c2202c0a9873e90170d8c1b088a08e7f0d8c1b0873f15191dc61b1836506c20d9c3b88a8d09a222840a984a68ee30d8426984cf1c6638c489d46b18d62002a3add0c705260acc44788af255645fa0e0c721040e088c101836306c242f42378a8d0c7e019487590ed052617640e04479a39a0acc37a870b08f11c86390836306c21d6a361c0f301e23ce43618f848ed30f8447a476580d20d8431f806521b6437428791cd0de245b47b6875d81e63cca3adc75b1db20ec476d475b876e0eb4771472187761c82283c3130a0d1d2626984cf1cbe398489d40a586c60d9c052473f89a244ea397c91d08062412392c64b097e44ea390c36306c20ef41da90bc8de703cc2f4cf3f040608e4853455f8ad215ac13544e18566095c0f141c18a1e00fc0e084e08a970444086896c8a4f2a9c08789628a4b492c40a41bfa2ba0d1498640a7847200e41f081bf2352029a286c23d09b9) (ReplayFast.packedGroup 6 0x35d2212cd5f02ce3682205c00119a608ec67741fd8002102c0fe8dc0881708ec11c8d2286a7000417f82ed0492463437441fd847a342a0f1ca1515ae2a440528aca8227000466b8cd319e633bc12b823b160d00f600082ff05da092c24f849908c638246798e69084a00f41da8b2c80d7327c5c885ab1975019e3b78b7680ab127c24c84631c020f146fe8e0907620fd4634403d8002371411d8e70801700f467f840b001618f4745400b802e019c02a80011b9a00f467f82190066193c17d849f0c863a2400586e30b922ccc6f881b10a764084354406780d6019c00b806b036200f40008dcd0c9e0bfc32682ed05f614ec28285150a2e144c94d8e890e6e39f470a824b052608ec585406b855a00046e6803d19fe086401982f505f637c416182c10746078a02ac0011b9a00f467f821900660bd417d8055055a01ac0898df1058201ec0f1ce4d24421bc48b6800b0c6e3a22089c0550c9e19340f8807d03fa393428080011b9a00f467f821905da0bec28a851725363a2439b8293154501ae17a82fb058601e41624055807a33fc02a80790225015600b801d0c9e128c180849900aa3a2c0358e4d0152177a035cdf10a66015474580011b9a00f467f82190066193432581691cde18e4744800b0dc617243b98f631b5601cc22e8d5b0c66096c29e8e8480ab37c402a80011b9a00f467f82190066473437886f722da1ccc0058e8903c601cc03d8d5b1c9a01ac9338e6083c700f467f811382ba36aa035ccff24821cdc9058e6e807b0bfc24c82f505f6127c70a803d00d601bc038806d1ab609946f88e4d1b560b0412a82b10a463a2c236844d16c100f60008dcd1c2a085417682f505f6127c01e835303c618f432182c3058a0a8c0898221059247ec0208d87088205f426443538002373414986431d11078e01e80011b9a385410a82ed05f6127c3218e890546078c8fd87671b0e38cc220925883c7005c31e8e8b0c9e0bec24f82212042205c6f84067a2c6393201ec03d1be2458c24c849f03c6019c23182212061019e7378e4d00ce078c0008dcd1c2a08542a28e8b088e088456741e39cde05846d54067802e06c4327864d075a38cc29d85170a0900f673780011b9a00f46d581e31c9a149c03341e3802e36ac15882f505f60774160864f0c9a078c2a180650152227c28241e38932127c23383a0807b38540f186f10dea45b4385803d07463a2c29882b3000237341d084450c1e136c1a980f31a6100f670a8e6f03c61bdc3998e4d09c200f4742852724c210a2293c3b11cc1148e0328b5c89c30774737849905ea0bec24f82c308c6037c0b38d86807b077401e41e38002373410a81e31c9a14cc3bc842981e2356a0f1c0011b9a08541d18e8b0a620acc27081e308523a12281c411090210ea27dc325055e0f9433044f58452195c1a283030df2001c039857306ca092a276c017068a08a4140913919ca05cc1759059005642c48b444cf85ee0ba4150405380a61cd47868774817b005c05b92788167005c05e80b28993152c29343dd84ea2cd21b3c0170a3e139a1b2c017011200121b1c01323c5087e10f8c6686c3005c3138a9683cb101c2018c6c83833bb40b18fd282a7054c0e08f3f07ba3cca0e0c3e107c6432a0a9d0ff1e8a0f7c86b40a58e5644bc8cd40258d12343200bc02503361d940c98017014a054c237848f090a070407385c506964564257873f0b8a1efc3d787e30f6a1e6c1978405099a1d3c3ab87870d3e1e9471e827525aa1e5a0e0c01702a6123c237802503361d940c980a503821efc3af87b50f1a101491f41c1804a066c257876482a700940c9801706c20d9c27a843c8053039c1a59158804b009444a8025002e1cfc0d386cd0e4a054a012c025002e121439f86cd034e070401488bb0ab6233a014c01711c6047c36687650382140c16d887a804b00a400b8025091a1d92012c73f09960092014c73f0d9a1d94012c1a709921f2c3e84017802e236c3b2401f87f63d3200bc7d70b8a13ec276836506c21b340d084d3099e005c89d86491242007c07785d511ba0fb42d1401f8b8a148a00bc029002e068409287d706c6007c1b0802519ea07943df8921122a043c3b6911d1a6635b46b58d6f01a21c3468147258b8a341c39247d78052005c45986cd0342134c2678125120a1f5c087892a920b361c6c2913a91eb0d2c7f348b38eca12a44954819897e19b2281c5030052007c00b836106ce009446d848f191210f440c81230fa31f4445948dba51a1f4455f4819891e2062467c73f119d1b5e19d86b308ea1b5a402c33d23fd1f767bd921321711f1619f91488f77030c124479f86761aca3c7c319239519be1a1866e8ebf1efc3f1872b0f3d1cfe0d28765033e1cfc0d287650ebe49fc0cf88048f0308fc11c90a88ebf067c0d2896b0ec91cbe077826a8dd30bfc3c045238a461ba472c83fb1a9d148e2e283631c86148c71b41e58b8a0d8c3c7875f03ca395a38ac20325524be22e2c7150eca06842e287bb0e2a1d943b687c50e5e12ec25a892e8f8b17143dd87150eca1db436687dd0966054c3e247bb91ea1eec25d88db121523d625b84b911b61f7246ec0ef003e001489d82ed05fe000412448db8e2a1d9436684cf0b8a007c00b80250c92447489d80d100091cbe0a986cc8e2b1cbc38a88b2917f039c6f747158e5e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5b414f812305e606bc3d38877021a35846ae82db0526058444d8d7f1ae619041ad41e185e605bc0d8801d004e06d40f0429f802a009c0da81af05460a842ff8124853323a44778309116d091e25f92c483c30b040e7d21d058507362be81cd0ce6125c8a882e90ae107361729150819314948c340b9868a08a4135816d06420c0c14382890d7e02e4064802a813716ec33a408983d645fa03bc17102e600ac67a92ea80930cfc189835b009201dc17c863f054901de04480c705f60cfc18991450452073489581cf162e0224672804b013614040f085a700ee44e40cc82470532100c5318c951aa2304a14ccca918323544534424784520bec044833f06264514672804901e603bc05a826500f2091c75581631f35091e0ac815d1d350736044833f04520c4c58b8049048e0a9c28d80ef021709ac273826480ef0cfc189835b0d1a042c044833f05f61d6489c8313228a3394114835b039a44ac2d881cf0096026c2d381e10d3218ec322819901de02d4132807700f211a46608bb90e76292416b8a1a839b022406380490112091c153851b02160cfc2cd80ef0abd042e044833f04520c4c58b82fb228a208428080ef23a1022617d9139067e1d641148313227a09240e680890b92038c7234089862608a419f8b170112039435f4089a3a201d43e2404984520bec189833f0092332c175830280ef01dc03e826480930cfc11486f522560c4c17d8299060602246ed81c5053e128495184ed0092339404d817906b603bc132812500f2042c21d833f062619141ad410b88b2126c2d3842122c21a0c31d86f90216111c6ff821b19d1111e0b08169199d042e223810b19d1111e0b7844702d233e2223c44702c22bcc39d8a188df338e40b08d968deb144c19f82fb0ae6001c1148313162e0124672809b0ad20f14077847885f70cfc189835b05f6000426d43a7850213b432680010dd20e9c15146e3846242420f3c19f17fa1b8c37a8c1d153a079a37ac1a10952308a372c1fb04d11b8e0d08c2309560314609462ba266466a312c62b0c4a0bd2065c325023a032a35fc2290d7d1b3611491590d7f09948a1836704911a7e25e84d48a7b17fc32341e785b62ea206ac4bf0ce214f4339405b826a385a019c033041a016c06a81e6835314dc0d442b5856a0ac4838466da0020acc7f840af847a02ba282c31f0bf2407a279c4f1050213cc274850486e31cd41b883f28a7b14f48a88569025518e630e86be8c6714d493d462d80ee0e82307c3f30e5a080a301c4bd243d0fa602683e9071614843304017802e44da2fdc017250117ce00b8b0c8bbf005c2f945c9802e2cda2e2c01719a9168e00b85fa8aeb005c73140ad802e02b22a5c0171ced151600b8a9683c3005c0f04431802e10c2213c017084d149e00b8d288a4b005c316409b802e026a224c0170891148e00b86e48113005c04444e7802e139a1d3c017074d141600b88468a03005c40744e1802e20d224fc01725cd126600b92ec88d7005c3014429802e4b92211c01725e1103e00b915a816b005c05a440b802e40821e2c01723810d4e00b91988257005c09542f5802e1412015c0170055092e261861b0cd907660ec8f8d07ee43ca0ecc3f507f23e120e3c0712419044e02281d880170acc0054067800237241498e86807b03ec81f400b856a3632001c00b00061914326800b09c218fc000864f05fe0bb424f8429007a145c289843b0496019c7008e0d0946336c6fa842307762eea033c49f08760004324805500ce044c6de8dc71b6a0eec63d4113822608ec7328e251cea0eec2354113950629fc1498e2b077639aa033c0550002334c20581c719ed01560008112807b193432784290c76138400082ff05da0bd417d842f007a06c427b8eb70586158c2e98697049601540338113842a086c6694067a4ae149202ac1b11b6e3b9a01ec0170c9a193c214842f0c761924270863f0932127c595850508c614ec2a4805506a607f401e84a3078a36dc554403d86a621842a4853b05fe0bd413381130c9a193c214864b16ee103c3b7803c80ab0bfc17a842f04ce18fc000864b0e1e01540338dc51cd23a042358e288853005c925842889c3000417682fb09b718fc15144a3800236c41498e0c80ab01546fc42958002128c6e382951ac5128e14991b483fb144c26d41e3800207f46d88d13047e3812001c00b05fe0bd40f184a30a76088466c80f104d6174400144a38016078c32282f505f6128c31d82c28947005c036864f0c9a138428080950aa215640cd84a30a0914060cd91e489c318ec036864f0c9a1264324864b093e1384009801523ca05442318b2b0aa6066434d44e1802e01b404a85510aba156434d85050332128e013814a83c7002c322800b0c760bd417d82c503c6109629d82211aa9078e078849f0932119c00081e3006e08541058dd083c70bd424c8191093e119c17d82c5084a0bfc17a826505da000407982490086078c04a803704fe128c28b85130aaa228427044a3802e09fc25182ff05ea099417680010492002c327864d0c92192c26d83ef0ea622842ba84e10a9a1414477885f014a1fca270c49909460bfc17a82650c96127c00180671c121dac8b98d27014e39c20f1c27f0016193c25186490c96022c0f188a10a2e1d4c1f784db8ba61672214c551242d1096212815902c2) (ReplayFast.packedGroup 6 0xa621a0c2db05f30a7c17c8022864f008c257829f0b62008a167c6810d610a7e150829f0636091c16f80091061091e25d80238fb21f4c01184ad0f99008e27b81b1003a009c01182a10d2a066c3c882cf0fbe1c8425f82470f4e052c26a879d0266122424887c70f620e943de80eb01ae0e3c7ab42cf83361e4415082cf0f3a02943de4309896e1eda167c1b105aa1e9c1a28dca856b0c6c14f429d9fd23d9495f42998b76099a0f1c4bd090213520f0c25b04b241aa0a3c1b103660d2c339409d8a4a166c43f403d8e2e38f2004d24b001606c40d9855d001200f4078826504d20d348ed40098aba002c14c80090c76157492580f1013a126c0d881b3036a195c16181470692253c4388801014a246204ec1b1058e0ad445640098ac215749258207001606c40d981af01e2078c004803d04ca195c95582c08013081c925855d0ac2078c078800b09fa13bc0d88015004e06d40d780090b3a4b4c32e876905ca0b0409182c30c4600dc913888a8013081c925855d0ac2078c079800b0362005400e8027035e008c04e863d03c20a7416085fb054e179c0928789090a0fcc24d827f0aee0ad47fe85790012113445342c18582128a14ec63d0aba06c400a8027036a06bc16182c705ca0d1c955849b0cb60a848fe81a7025223b44458577244e40d20f0c1b1036a06bc41f832705b60b0c9558838813b081c925855d0ac2078c07880f30016191c04e8065108502763238561249613bc00a809d0ea60e241f784970aba078414cc8ad05aa232a0f0d1930c1215847118065053102762ae924b040e06d40d783f3013a07842bb85e706124b4c1a081a71a9200dc149888a813b42d481a909b215242bc1db809c83c703c4079800b09fa13bc0d88015036606d40d786430c6e0b3c0f1829f0bf217fc14e82e50b3a0e2413282c307e600f419385771f7a40d484d90a9215e0edc7824327907e0b5441e41e3803a001400581b1036a0a840d381e30c920c9c17282c3068311641608340864f06cc0da8303068e0ac445641e389fa002c277859d064e215400e8005036606d40f182c106060d1c25142cf81e203cc00581b10366007401381b50342064c16782e5063a0994161803d02960ad4251c87706830b6c44d42cf859e002c44582db11950b3e27e84ef0bf2167496d893d0956240201ec87110aa09c4465400b80160cf4172803d033e0ac215ac2b50cd900f6005803d067a20f41a082cf10250d0619e833f10b60b940da81af04de0a8c31f8067836206bc6eb903a807b019c01e42cf8aba22b201ec00b068200f43f48341067a0b443f6403d807a002c1a18897067a0b4445a403d801600f419f82ce807b128c005833d0652136c01e88572466224201ec2a1242a067c01e87cd0b6312d4492403d80160ca401e84a9246621fa26dc8b1242a229425a819f0f4d128e0d8800b0f160ca436c818501a60ca43338357039d0c5e0dc826f20750b3e42c833d067e0b4442d41cf8b4e1f7412c82571ee9019e25682a100160cfc19e8341065221443fe88a910da221413e830b0db2467201ec84d096a1e62005c317039e0bb41ad869709fa13bc324859d000606c400a81b50c7e18ec2b082c3059e078c25184db1022204c14a8067007a002a251c4a31115136e0798054859f20e440482cf10790c5e0e782ed036a06bc26d835a847f20c40cf8640839f06cc0da81cf06320c0c003857325fd073e0e7823f10aa15742ad85b0847f073c11f83168aef25242bb89008b63005400e8094862f06cc00e81b510920c0a11fc359039e0c5c07981af047e22bc796823f835e08fc11e903a83c3078411f823d206d078678f823b1e55073e0f083132496073c33441e186b606cc0da835903c20c0a18bc007062e4512106c81b0b6241bc1068ed68ce7039c132431786260c5c0e7c2dd039d084e75982132039073e0cc81cf05ae21da18bc669062e15743e9855d09762522334c831062e190625d87948b930d0418c91448b63085c1048eca8b3704343e0449b8362007401381b5029a386c0a84421836206d481c41cf8362007401381b5067a073c0d881b50f510b2e78d81792341051e0d881b5068e051c31182ca854306840d2849b034a108415082db0ae312ec46842a18542108621081a1034a12d424dc49b0f41149608781110f41128625085251f960ee47e14525875e0ecc7e244a19d323a5c1d58e9a88430c24246852510fd0c260d08421002a009c0918309094212d4292c1a505b62302250c4a108410c2634583088943069424dc2db0f550c262fb8308857b13542c6929081c3038415e904885b30b3c16c889a88b321dc1588319058110860d087a1084212d443f4421802a009c96b81230841111e2fb8dfa88431a2c2fb848d0613419c21f42fb898646fa158c027053e0074158814b03320b0616882d510f10ac60138015053e048c0f081b1036606d416082b106060ca416882d510f20cfc1a0834310b21fa444b8133233a3e5436f82b30f1a3e5c12b86688563359c1588d5e85f312bc44242c185a20a7c3d082d5021e21e443f9215054312ec44841e18362005400e802702de05b414f812303c2052c15082c10fd204cc6c58d5d0566059c6d3863d1b3d0b06013801d02de07840a581b1035e0b041488d89056236b2160cd6505623572150c027003a05bc0f0814b002a)) (q (ReplayFast.packedGroup 6 0x11aa058c00908510276004842280cf00242074055801202d2015c0090815009e004874c804700241a9401d801204aa00ac00905e9002e015800980aa019c0d881b500120b0c04e800b0d2e1a3418a80b0801306c400481af00ce18fc02a8207002a007401382e525560a840a3809d068e0d24163814d034e06cc2ad809500460b7c43c41b3836606bc29282a10012019c31f820709fa13dc2778015004e158c34d83c50b3e23b47338128828f0d5c03340558c76019a011c009036206bc5118055041a45141698293068a084c011814680cf00240d881af00ce083c10a902a832b083c10a8eb08047002413a8022828f002442e826f0045027600482df05ae226a033c06700130a641238195028e002427781b1002a06cc00e8027036a06bc12881a7047e44f4124812305ca0c8c17c82250aba1584078829f0c7e18ec34d809d05860f341c48dfb02a10a7e0d792251f8102760a381b3001208fc89e829904a206bc124832305f200540138123032a191431f8443013a0c9c7df88d10bca230211fc23f028d09460a381b1035e09443584299828e00240d981af0a49091e15081470366002489e823f836206bc1284195828e002411b8022828f08fc0a38195102a19d414f423f832a20540a381b30c920b6c408831f145a0b544094195828e0e9441884bb032a1e520a3c23f048e205400581471059091e11f87e5036a0d4412388330532008c1388237101a20b425183450b861a2428242998fca091c41986c5065a06c41aa871722621e1c14e880d014a207a123c23f0d8a1f9419681b105320d5438b91310cee091c8398813224a0ae44ca90bb0c36209214cc02304e2203414c882c8d8b06cc0d78305060e20242928794848f0d24123423f847e068414fc2b5105108fe11f8815053e069a358c1b3035e497400546998d8a1d82315c62b22f9091e8cf861d1a9a091a24dc097093519ee25e8489089519d60cb829e8903104424084668cdb168c2078dfa8cd31a2c32c400d80be025c00645a9850e4b0a02cc5a90476016231cc61705120b120bbc497092a46840bb8f1a8c4b17dc344920f0b0e15f432e82e70a92473c17a46038bee34d21e2c3250cc10e9e28a85130cb10bb6009800f02a10bae0228d3a856305c405a82ea81730d14975822904ca07dc31282ed0c720bac18183150172180c32b82b112ce12ec56342b1868a4bac114826522b20e9c301865705620d14975822904ca07dc17680b922b20e9c32b84bb0789190687083f28c730d148ac822925d609940fb862505da02d40b88303062a02e41d386570c720f144b346398452195c1a292eb0c0609940fb82ed0172031c25d8ae1097225d21e2c2db12c50bb61a2864d0c964564327822904ca0f14176858b228d18961a282e7050e0a2405a86cc8c070d14114826503ee19241918603016a05c48b34603864619241a2822905d6460436643a786360e9a2fdc0c31539117615a845d25ee4b44192919708ba12ac15a92f725a22b7c2c782db05aa2a94713828115691176254845d056a17ec2c68ae88bf7117425484af12da0ad419291510d122ba22f3c7811e4d033e06788690b3244fc811824c8b931634639445d86a2117215ec3491ce5087e34782bc83cb079410f42bb85de0aea2e1c2d31dcd015602a8db684f3000413c41cd8cf207322d8c5cd229915de240860281370d3404d4571867a45fa218c2f10861152e0008f6089eb079c4de44db8d0218e2089c51902250bb617686e888f30c8473c445f868a152a218c2ff0861109e33f842688bb0ad49508325250e0b6c556811f11d9116626186250ce1108620284cc86830a242f043098cee015a16cc6791a190b061a1868304d90ad625684a915d64a942578975018a067c54e8ac705630b6c5574297845229f2123c1b12455035633d80d4828f0c8c16c40ed818e3462011c4db09fa13dc0d881b3036a06bc0768023062a4a8c1248573000e091c0a3858f056a170c19e8357052e03bc0e7c1cf1f2609548494297862a06cc0d7885b0a4a0ac20a3c315036606bc12480c3028d091e0d981b50c960d0c1814147828e1f640d981af062a092406384b9120d051e0d981af062a092425d80c70611008e26d81b3035e008c951912b06460c841a081472545008e07684db036606bc14b824705ca092401180f310e209cc925882c848f15cc00381b3036a0ad40118246856b19248fb4247835e06cc29280b106360b6c17c4023836606bc2c785250046091c25d8872848f163c0d781b30a4a09cc123855d1061091e2c78246852f136c14b82b511a212ec06187aa856b163c465429789b606cc0d78249028f0c8c19088d109761eaa076c0ed09b606c40d981af028e0c542bb8478828f06bc0d98525028e1eac2b88459034d03b626d81af0366149407682df0b6103b60d781b30a4a051c1a881b1002a007401381b52496024c00182b50582048c32b84f50842475c191832701da0a5c31b814d08ba110c208824d08be0f1c3a945b185b60ad4408459b869a0c0a2bbc0ef0491149619087ba89b7002426d8808894706c40d984a289b7002c16f883e8947099c13285a70e9102c627e84ef036606bc12480b12545126e01c91e723590b662c792a2853306c40d9829885a70b6443c82d310ed11660c782a0874b05bc32485c885f30be443c4299869a) (ReplayFast.packedGroup 6 0x19fc962824b0c1a247c43a85430b4e201c06b83ff0d5e061216cc0d5095a24cc1f480d503261ffc261893f0cfe4b14136824b122e21bc17282f10b4e444c48e885285970b6c443417b832e10dc02b895301aa12b44a3405780ae19dc165893b02f624c4709846c82f70354254894680af015c95a817b121e16344a8417b864a015c0bd88fd05b224d20bdc17b25690b2e346867711ad015e22f80570cee254202bc3db064a015c165417b84da092c1a6817a88bf0f6c30182ca88ab16dc125443781aa1f3c186c4ad0fb612a418687c287d30354256838b896e23fa165c0d5033a249c25888fe833b12a425588f8832f0b2c09a838b09ee0e2c0cb87c3033a1f541f484ad0fb50fa6344871f09d90e2e0c981970596067c09b81350ff21fc43f782db08361faa1b6c437087231cc32a90de8597065c0ce836d05960e2c0c9819f0fe10e2e0ce84ad032e0db41c5892d05b6220469c892887170674256819706da0b2c1c58193100d0e2e0ce819706da0b2c301819310050db63e184ad0fb60c3625587b9250e1f52165c35f089e1d2c3708505095a0b2c3e187ad242a1f6a165c2cb033e230a165c2cb033e128a165c19f11a6087e1928308833b03543e780d5033a0354282818283470c941f488e100a20db41c5851d0789065e0cb80d5034612a43e741a3895203540cec1930ffd065e06a850509521f3c0c1c19f118d03560d28183043e035425a87ac81ab060c292821f118a0b2c45c8471032e1fc422a84b311ae03544694183843e06941868525043e0694462818311ae0b2c45c847708be1d2c370919d09b622720c1c5270a4a087c165835f030622e446287ad032e1fc419d813508ee171435941838a4e067419d846b0a4e1494165813503061b6c356845f0346177a235c5270a4a11aa293c1a5043e230c10f8527097222f2293c21f0976234c94388cc8a4b122410f81a5097a112c466452382b63a5a280c3d5002913de3d681990f25120625e848089c30a046e1421f834213840cd821f09ee1fdc3dc8505096a12ec47e88f912121a2c0f144f7843e068427b85010a4a19ec29145258a0a248c25a85448a0313dc10f81a10a0219ec0f1868b0faa12ec4a545018a0a151425d8939250e24d227bc21f033606843c984f70ff6149c28084bb0a4913de0cd867b1005087e0d0821f0cf613dc25d87d489ef11bc0d0821f097a1354345867b1295087e23784e1059613dc2ef84bb0bca087c2cf88e4843f1a542c692872362087c97d93068bcb24e423b88ea8bbf1f2423b87b28b8b197c22745c38baa168e2f581b28b3f11dc49a44f791b211dc47e44f3809a1c72270c4f70d1613cc27045758d1e135424a85f7241e48e4780843e89e713dc34784f289c3138427b871f05b6223227bc4b9096e13da270c4b1097213822a2c5050f91150e195832d0fcd149e0cd85051005149649c8505100d148e3ea84b51251141622f865f25e911b616d88988597066c23682cb100e0b2c0d084bb0f2511b60cd846d0596063c16d87ea8a034a1c25a87f8893f0a046a4446d834a0b2c186c19b0fe106760ce81a30f250b2e236830d059612443ad849e88db0b2c248875b065a0c34165849108da1acc49d84bd09fb1a2c26a446d861a06843f083070596124436c86d5096a24c434584d502ee12e4487430d85961a2c186445586761152186c49109aa12f419d81a1061a12d43e484558d6611cc27e430d89220b2c26a84bd092e11b419d830d0da644c428086b30a462bf42c68934861b12440d081a50596135425e849708da0cec28286db0d5a1154291830d15fa16343ea445586be23f447c813508aa240c3048352861b124416584d5034a138c2918177060e0c3442045238ab624a2282c5010d66138c46287c9109e248c18281768a031acc47e446d859611b4279c1a503421da425c87ad09db0b6c3d1446d8d160b2e28084f3092211b427684d5092a125c25f84bb096e1f84165890e89db135425f84b3126111b628284ed026a140425d846c89db140425d84ed0ab61f52276c4f30922406436d86ad0a0a140425d84b709aa125424b85230a4e14940d182cb09d9149e3e482cb11f914961af860b08a913b645e82db09da21f2291c501096612ec270450589e6124434f45018ab6252a279c4f30d2a252a27ec6db0d5a117a27bc1a10fb513ce25d81a10d2a1f52277c929023e2232276c41b10ce228a270c1a10f85128e80c8183065a235a24fc1a511ad035622f874b0dc20c9406a83290d6512663a586e10f3d11b60d087c888d7068c3e4445f86be04d422741c78a86071a15cc2b90065116629d80148893163c33c92b48853160400a44279e82179a1e0c0c5064a163470385c925220fbc96d849d25b20f042364423a1e6113480a440f82ce3a52205c0e704d10e96341866e86c31a0440c435786ae043408889d486af268c0878bba85d708741754009801219b21a9c0090c490ac600482b086a3002422c40c98012032206ac00901a90c9e00484f285f3002427640b3801202ca05ec00901790bd60048360802f002400b42d38012177a150c0090b890a7e00485a2853300242ba40ad801202b2128c00908bd091e0048544847f002421342138012149a106c009089106d600485228367002428041b1801213820d7c0090e11051e004849e8257002424c40b58012))) (q (q (ReplayFast.packedGroup 6 0xbec6178c3b149e02945b342fb8046100c20382fb0ab6309a224c2d117e910ce01182fb0cf2467c722843308062fcc1688bac886719e48cf85fc85f7008c61b8403188505ee25587648047008c0bd86c483030b7c54d417b8302008c17d84ab16f605ec16d8b5085f710cc93a41818ebe008e0118433095a12ac0c0908b192e02946404181895212ac0c082fb014a19b405284ab18fd0bee25585e701aa298a0c0c4ab0bca035464a40b38b5202ca011c0230d8a008c3b084c30956186c2568a0d08220bec242812d08c632041c680d70301008e011867704da0b941848b7a804712ac3b080230866132c3b586790892467c16a8c0b077e2c6a3b5c4ab0ecf19dc13682e506121d962548c868ec3008c21984ab14c619fc8cf82d51485008e0118f288ebf12ac5b340238ebe12ac2578e030046270a224c449034d1d7e2558c368eb312b464044338866064c4f24757895a27ba3a8c2d516bd1d3616d82d51832127c5e8474b85aa2ea23a4c2d509e910ce0c984328cdb035463e44c586561d22219c66d0e7213142558433095e264a219c433095e25f44ed83fd13cd10ce25789dd05b610cc4d2474984e238f239fc2db17911ce60c984ab095e270a39bc10f1761035606a920e8bfb2fd41688bae83b736fc2fe80148097076c027804b11c114c60228043099e35da15cc53105710d462d98350839f073c3ee47338aaa00521cbc533072d0d461a183508e4b144c88d4399873214dc2344713903a429a387c4c31a791c2e0ae90108e13011c021843c80e301b403891608c5318a400a4417882e1c2203fc39b00fd16a60a085a88e1318a41a046f98a76158a37ad26d08c51ba66df8614881f490c0b4840e8dc33b540b08ea48da70714635913c8d9b3eec0ac8ffa82af3f4477581572021147e127851f04911a860fb81490d411b1625684ab16fd1ac638d86450a76336492d4205a2aa191431d853b040a11a2357c411090a1392353cbf717e60dac5f8457f845a15fa306c6070c19111e208846300f647e2219c4851b7e10447f684470a4a0e6421946a38b2e2c0a34ec4c30cee388a223c48508220c8c2fb8447232e44fc7a4468f895a12bc4e74675895e12a44e340cd86fe03341f94671996a12d4504466f8d12138a336c67711a9163e2c7920e883305c420c459b8c9608a42cd4667a2c642122b6c56d23dd196e0a481410015165e2cb8585002918d62fc913e8c4b18d4152461f8002369230ac54f0aae0052306c37d0875178620b85e08bcb12a42f245e7895212ac52f45e58956322a2efc5bb1671167e1cd83d28b2b071489e824d0caa31aa094c01b001e04a22c1c20d0b6e0e922a3c53504d10fa61f482648a8b08349144543895212ac64145278c26091a1c5c415071514962ca8583002914762fc8836837b06f4323445f88be2cea02bc64d2301003602b800c8a0b015c34e44f780ae1a9a277c0570d4513b6115829889470c541b6447b821a043c5ea446d89220b3a235c48f1661117e57181b9179910de25789fc87ff2014971857087d304041f443fd865e0c14395827122510fa603c81508783156c1d043bf865a09c4947919a8717045c78d436d8d2e3f8a0cbc197002902ee19184e307062c04290865a80af02ec257805686bf17fc733435d8d12191c2ea85eb06a7152405a430d8bfe223a16cc55306820052165c55322a600520e6c2890a8d068e106867081ab0d4c2c3857d0c3e185400a40bb81aa068c06a81cd0176250a0e6c0d5039a23fc943893e839b12e402b41a3924e12d402b4197882e2e120c1c5b3039902ee25d805781aa015c05d8927030612cc4a1418381aa015c1ff87ce823f0c8441740bb80ae035405d89430716035402b87cf023e23b418e83e8823f035402b87cf023e060a0a3c4c5028e064208fc0d500ae1f3c08f82ca8177035402b87cf0c0624fa02bc30d017612b402b81970176015c23f847b08ea237c491892906ba0d7c41586890256068c1cc90c8832f11ec49640bb895a015c05d8475242a180c49a8e13032d06761ba932507d9065e44682db119902ee05d8475127102ee7098893033e0b6c469405785b212b416c8437032e015c49c8325095623f4254819f11da248c462811f05b6220a02bc437033e0b6421b805711a602ec2558908817712a449680bb023e0b6c44940bb86ba0d7c66e88eb123e1014266874f0ea21ce438983fd077e034c04080c501e9015e02b82d9086e067422f846b017612a41b6882b12510db6192835d06da381c733891b080a239205dc0bb083e05ec266874f22621e1c953860905b6064c3f5901909de04b41e040bb899a12a419782db11021d3c3c386670b4e1ce41af891301760ff4395892901a621ac2c686e30dca0b4a05dc74f0e721e1c1af891305b60ff4395888101a621ac05d82a088d712ac25488f902f60b6c43e445f85b2117c25588bc88bf067416c8437119a0c9470384a9118610e42e4419d886e0c9447682d9088e067216cc43705b20ffe06a893f01aa34e41f4c88705b6060a16cc0d51286067c06a88c701aa12cc1f4892701aa031454e82ca82f710440bd86051fda047c54e918d0881008e33c92b525a615f422a802282f71044302811f090610fa02bc437032e035402b817b05b20ffc25689330582231a1ffc9390582234a16cc2d91272252c30d84c306be) (ReplayFast.packedGroup 6 0x49fc90a878102821b8c4d6414185a200f4258927f028230443c084b913751e060cf84b0828300f40a084b08ef327844f5840113ad170e344858d2362170c32c44b18f022ecc3bc84b084eb09d41388a988f031de416f82db1555187e19d91310f0e3fa480c80d3025a4b54690861e8ef3157401e4775814a310212ec33904b900f601e8c57033e27fc25a921519591dbe5f2868d06323f8c1688c228edb17dc39fc48f03391bf619f878e8dc712d425c8c848d63188c0f5923101e20892258c2dd158500f601e876c859b154400a403d859a00f425885bf0bcf0b7c57a44b194ea0b34660803d0ede1dca166c4b1192202b401ec03d194633045ca83fd169500f601e8c23059a39145f2403d96962e5401e8ca307fa330201ec03d232229d201ecb4b172a1cfc195803d19922e522dfc0e703d6195c918840b0462452a2a2c5f9050206c435840ad869a19dc8d88545015a0b9c2df82470dc600522dfc6770bd6463a2a2c4f10b7e1512169c59305a512c62f384b1032629d2258c76d096233041928b4b0ee617e495c82810ede15cc1518b95036e1cfc120c227098a1bf4120477385b62f92258c325061212c4656476f850217e427090468edb0b54611461f868a187a025c325256e012a39fc27116951a46177867d85ee180e142810a8bfb195470745e7897227fa2f2c34923d9166e33f8e228b1714e41e94543801e03aa190c16d0642166a255c5530029116e30e91dd068616ec1b682e7042511560f2829d1c8a05ea14ec455095615b414e8f2883cb1154255845b032606642a181e51759150e25782db1385116e2f2845502f612ac22d8325033e0c240f28e0288b71154011814f02f612ac265867708b616dc0d39215024e3e842a1858a8bcb17944f245b7826e04d4521445b981e0b445e2445588b611540bd8e410b6d032627480c88b6f116c22a841b1419116e25484ab02f611542f385b7064a116c2fb8c3105b62f0a2f3c4550bcb12ac0cf84ad1e520b6c5e545b7833e11560bd89e5232211522a1c10d021e2f0a22ac9e5099611540d3817b0cfa239a22ac9e502f612ac25789a505b6270c18c867d1fc503262db80c888a3022456f44078cfe11420bdc4ab02f6115464a417b88aa150c0bd84ab0046101c60984ed88ea1a42203c76d186505ee22a84ed0a86101c2558c370bca11ec0bd45e589561cfa203c4550956101a2a1c19909da12ac01185430bca12ac23a84a90bce1a4452145e79b5e485460645e5a42a12a46414543a43613b625585fd08ab12ac2768455095a325c30185e489db11540c984ed0952115425580230d121da43018bc30a86179c23a813506761ad43058c0d05b6050470144ed895612b4506845509da064c53246918eee04dc34844ed804612ac6478475026a0cec35a860b182a106c5e582db033e30e222ac4ab08aa12bc4f289dd09da0b6c4d2476d85aa303a22ac4ab08a91dae117800a88ab12bc22a89c28ecf4774390840310451d965fa838f17e11d8609b8135147d114614083490c3a12941094347826e182c22840db863605bc1a38281252640f41518cfd19e20a6c0d880da8d8b2d242628b92899f131c07385bb01360f3413492d520610d3e1a783e9079911ee1408cd0845711ec4d5811113e107c606181c5227a133c11582a1011607c494c46a185ee0ba415244ed8d121c7a06dc4ed01b51a46305929e8cf3067c62f443383ee022c1124301811a03d2109c2c5058615742a48cd882830cf434888fa81ab084c18080d4804712ac2198761004605043a6811b0e7d050625587610866050433c8d3903c919e60a084ab0ec20a76256867883cb0b6c3624141804610cc14e87650237188c1a2816d063a07941408dbf1ea21a8430880150282094470f811b00160a8c117829a8ecb12ac3b082db095a2f2a3b0c4ab0ada10cc61b829d1e5110ce3b287610046039c6f78433095619b23b2c433095615b461b47618ada49d23afc68d0ed115b60cf845487b30b445da411d8ada04741ec41ef8b7207ba3acc34523891d3616a81e68d630224823411d8462099a08bc11d022e198e07180e50015187e0f592770cad0a762a4812a82fb0d140b683210452030c4a280570a3e042a059c34522621e1c680829d05d208bc0fb8067016605f2303c11103723ec22c5c9a505a226e22c1c33d0c46469c1b6445588aa2792219c43313c9115690a89dc804712ac01184ad0b062de45bf8455033228ac33192150e99160e25680230956160c1608c97242a17922c1c4ad004612ac0cc8583242a1d7c05285e68b0732040528a6488ab0b045c043278b162c0a0f0c32703c23ddc12b8f708807150466c41d18c0e04840e84351811e03d2193d0ab210e09547c542058d62081217dc68706a10a6e14d861e85f313c42c142f38cfe11520e6c617039902261a2808883cb0d14193407785e601da06ac31b05f1008e25582fb0eb20bec25580230806079406a875f895231f217dc4ab0046100c0f282fb080a0b7c2ae8ac88807100c255855b0bfb12b46494403895617f425584030ab6298c5be80a50ece32523a6cb7b014a179239cc2db17a5127e16d8bd08807100c17d855b093d1b1616a8ba08cf30b5460a449f85b62f2424f866d85aa304a2fec55b18fd10ce06a89dc880f12bc4f1440380460bec201855b0e990bee79487390866)) (q (ReplayFast.packedGroup 6 0x3ab2011c02308ea033c0e282430ebe03b425684a902ea0cf412581a3061a0bca0bac3370d661b7c3c684a9095e12b43af8adb036e0acc0ba89bf09da2822159c445033e1b4c50441b7996a36bc60f40ed819e090c076875f036e106c1af41b78ebe1e820d1c313158903b6067824300461d7c56d84ad01d905d634b831311e638b2076ca4d09da29ea067c0cf0046071412180ec820f0c7447640ed88aa1904083832b02ea1acc25691310e2e131416f82b503462224076868c8347068c2ca925482eb190422a817511120d7a0bac6410f41041e22a868f11123132067c107019e05d40db8241895e12b450241b78bf612b425482df05aa2bac0f88c1e82eb1a3c2fd8c4c819f041c12184cb034e033c22a410780460714121810724ea05d422a888903470cdc35991310e2e12a42568c4d098a2d0a0bac45511121e82083c2430996069c08381c5036e0acc254847b0f51041e159802308ea07140db817b048611140a7876902ea0c7c47680c5020e19140d141b7856617e495c8573063e008c0e282430ee60e3414082a3036e29541208a26871b090c3a68a3f09da2962159c24309962bba125c337088a04d435a860923fe4b8c8bf41a3866e04d43598f0f1ff61b6c89886b50da21ab43a7816b089e1334040821b071a0e5421180f524323fdc15984f48047068c011824b0cb2079421b4659833e068a125c1a3004612bc12544e5897632e2125c19f13f508b60ff9072830b281c05289ec804707140d1824b0046067c0c287710e32104434b85ff090a139411693090aba1cd20c2c1c5058212b40cf818501ae1d7c6534185866e061436f878d095e1dec503457f84de23c2193ca690b5629e2125c1a304861d7c12542b78baa09ee2a4809c84971e84709835e8347115413d81c50cb2092c15b84ad0f0232843c080a5233632f4898867f0e2e1b142c880c70df60c9c2bf929103450ade3c084ad18a5097e15b825e8d1b12bc4c4424b8d1a09ec70987810cb20714125879c85e70bcc64e479d895a12a43ce82f3814a32d2125cdbf0cfe0bcc255824a8e8f1e043474719895e12a44fc80a513d11c4661e80a5189d1bee17882e52225196613d82430cb21e042568a728cb3090c26586591c26069a32cc27b04861962346c24324e919663c087a0895716cc255435f895a12bc4b04305895e12a44ad427b838a0d7c628845504f612b465c427b86560c7c2fc86350cc219745a38271044e0c1426287170e321c4437d827b0cb110de256843686bf008c12181c50f461e943a3868d0f56029492a835f095e281a3d5c4af13d91a3631a8e45095e1a34503474784861e943d58e13095a1d1a3d5ce13038a391425487a99936029465947a58f4a1e9e257895e8f4b384c2548a6c8f471e8c25789cc8f47384c3c847a1895a12a4537435f8986186c1af8411090a111c37684628f3b12b42548c9c8ee729541388a268adb267c90a899683cb49fc22a41c5838a0794257898d0ada20ac3b947778986166a2b6cb57038b1ddc3ce856d0f02067c0e2479d8ebe12b45cd477788aa1e743c08777038b12bc0e2477788aa22243c087768f3b090c93a8455111212a45c54777895a12a45c640cf818e166468f80ce848706643bb8243176a08fc0cc877704862ed40cc8777048605ec3cd928709522ec23cdc4ad176d1e660b1815d1f411e5e31e911f09251e4e75781591d3d1dde3bb82430f251e564da82d712cd1e4e0cc8e45047e12b462e47918952312a3c7c1cb24d11e2e2d58c428ef71cac4f64777848612bc0cc817b0eee064c3c089cc8eef064c25689ce853b17fc06d4243853a090c257819313191dce2568b58853b090c0f28243053a1dcc0c191910e951dce3b9829d048608fc0c989ae8ee70a74121823f09762faa2e5c4a917b10a760bd84af04860a740c989b3134e0ff44bb866f135d0a760c984ad1361090e22a829d095e064c4ce8781038b12b44cf40ed838a03b2116c31b0486444c11685350b950a7614e8e45047e12bc256819314091dbe13889868eaf09c45a74747895232c2351c13d24e508fe2a9823e853b0a74351863508a91b4e27a877713f51a8e3518641095e064c50346a38c8212bc0c9868d930e0ff44f646418f021152313c6a3002918162ff841502322c3c21f429d8c0a12bc0c984ad053a031c25482df13ee25d42ff86d28c0b064c2578605095a2622302c6050c1f12b4504460587fa1d5a2f3c4ad095e26c22ecc61722a516562c88d448b1f031c2c8864101d9150e0f5861d0c4e4b2c2ac82468a4b0cdc91e451d8862099a280c2032576183a271c3f307de0df4280433580e645ec01840bb80a20e1a008c0110a850236048808d001500f601e80bb227e18fc27141f581f6470a061c3470e8e0cd205dc0bb0ed21a3428e8d41017600f42fc85d90ef61b4c14180c3017e049438f8fed0c0a16543bd8055050a022c29281f52531147690d803d0176147469685e718ad02ee01e80bb0d1a1fd43b74123801e048a05dc03d0ee61a242c788c90ab6049c05d878b176630d46248c2923a60dac7e4478b8ee600f4464858f05b626b425a8bd68ee71dcc62b47818b1a4ae20a0d27f034d00f601e86890ed205023bac77518b5196618f8d1083071a242c686590bd6343417291b1030608346f380148dc7038c97044b1883202f20a0c03d0962) (ReplayFast.packedGroup 6 0x113c35583f517a506460628a3d146a04962c685c9078a10e447040ff819200a422a84af1362163490784a9135103b622a80c9048600a40cc85c3095a2edc16f855d155d0326256828d08aa03fc14280ed018a067c0c9813b049e0b6c5b88a57188a2c9419b919b189a1b64064819081db111407f8285051a115415984af12c20b6c4e786870276116c127899f137e03b44c4833702490ace0cc80ff095e0a1416d89ce850b060c22a40ff88aa0acc0cf882b050a115415980ff03260a5c415819f051a11d416d8a57164a157409a879f043a2b1c39d86db03721ab4101844f07ea311207fc455056620ac0cf8285057a1154159882b033e0b6c5b880ff14ad0af60c982b3895e115416d82a103ca1a5c50484ed137e06641b6896105ce04d48f0873b24aa18242d3911f056d0a8614689cf0cde4a1c344855d12f2049c4e3821d0c0e259a14dc2db13a10a1616d8c6085070b6c4da40c98cfe33b42cd861d019216cc948829f1eba0272127c55d0b1d092e1938a30848f310c2028c2a845f0d1496441d7a50e075a116c0411f4908762c781d2819313c406441fb89d20be20f6c1c516a9008e146802283af12342ba41d1884e080a0deca0f146607140ef826f045906de0db8a1d047a14ba0dbd05d0a1242ba0c8c30b04fa2ffa09dc67f0b76129430982b6824b09f4904412184e218aa08cc773146104560dc8500821715b44c741078ede267207fc0a51889038e629813b17fd037e2dd867f0ba900a606f80290c960a34011834d19ca11540838321063608a406380b7036e093c28f80ff001500a622a80df06360a3401182292226132c146802301be012422a8029034e23dc06f8455051a008c18d8229018e093c2c2913d016e132c02486350d36041c434847901c60a840de849301ca36fc31381fb0a8d041e146802301be132c024811481bf037c22a40e3816e041c06282a101ca0c0206fc4ad024212bc07180df051a008c0858125111212a43c08cb5080e0462092c2d50f0226fc9598a088217048408580e301be0a34011812511121e0408c84e102eb0b7c22e4125895e11ec16a9287137e138416f89748243038c06f8121111234e4626412181c61d1c06f41158052069a085c0290216222406f8d390f41042e06f8029060a4a1c1af40e381be0a34283802281bf115425680e30216041c08a888919c20c740b680df02320a340118345050218441288001045e002c0fb917f015206c208cc4a9189a0b5460f410b833e038e12080df88aa037c1468023063e17e433085810a8a1d7c07188890e9a1e42071c75f005249d205bc22f01c60f5c05b80a081ff039433e40ed93fa26544df40df89d213ac169400185021d6400082a28053115414680230052037c22a40e988764c9408c83ea81bf037c2ae80df051a008c07f86b70bfe0d2c07380ed021607440908191092a0494306843b24c60dd4635826b1ad206cc142911f0ba20194074931105ae11d46014125851a008c06f84cb01fe039c1a585ff02160744090927305e60acc0c880ed091e04942c4809d0cfa1e5a092c497240210d46924121851a008c07f834b0bfe039c08581d102490466209809c81bf037c22a40e9886e2b3a06fc28d004603fc07680e70bfe0d2c265810b03a204841e6824b15fe05d406f91a316e6091c3c78d1b24de45e206fc4c70c960d2c2ff80e7021603b40b780e90016181420a811905d247a406f80f481d349bc074878f048e19ac88f4175851a008c092c34f1cb504861a585ff01ce042c0e8812101da066434d812502ea0bdc141823504ca06440f68497001602f40504175869617fc073810b02ea046442582a7054a0ba48c4826482eb039c0eb926f02e9075e1a5816f0c220a94151829b045e087400541d181ce0a043518efb02eb05d40054125824a0d3c47a4121869617fc073810b02de192418f871f1fda0c24300855f0cfa075c181822f001603a42a8916482170dfc09081d1057a0fc42208413021503b624280ed028d157e141860487e30dfc0908e5307e1087607485510b81037e1a582650cae0f3410e80df054d03fe22a80ff032611ee3c09254886f2acc2768ad68847184412843e98c860a9a1e5c34b1bee051409f8147017a0d420a3c0e7069637dc0a2813f028e05d605e817481ff064c07f439584d2099429a843086e31e643c9434f85ee0ba40fe42bd85ee0ba481e40ff81fe1da492a41fda5362e0a092c5350b623f7487b85c10c8e0f2c89140ff851a008c26580e7033200a407f82811df6049426388230e42179409e81eb0b7a0af405e825125120a6407a83711aa5054616f8972824b0a04014869b063e4ae42df85fc81ff03fc146802301ce049472280290696157c0fe40ff851a008c0928a6701ce0f340c983950c7618fc2a88559069e00541428dbf170a0bb40a880ff24de0a921cac28d0046039c09283cd0052064c1a58e5b05d20bdc31f903d1cf50e3664d810f13d9049614680230996066434d834b2572164c073867d0b0217e418f8029032617f4432903d024a0d3e31d855105fa00520ebc1d70bfa31ac301430d808a410a179c76b1c8d0ace2dc86e484970bdc140834e846b0bdc1f4402981ce0d2c0b78229063600a40638b170d7d070e8f581e8836f08a418d81c283473e3c87a83f7220d05d6117928881db10447f040cf846a)))) (q (q (q (ReplayFast.packedGroup 6 0x12bc004804b0bce002402584550046170c4d74009895e019c004804b013602340cc835e811b0024046409b811a012c22a927f0332257a046c2d100960a0a033c009009612bc03384ad0601019e01186fd013500262578067011a00240cc804b06bd00260338009004645dc16e82b480cf019c90a808d811a032416d804b1399026e02592a0811b008c04d88bf0119026e0259274811b012c16d89c880cf486c02580fe801312bc02580090c1e002402582db24362742025c00902f600a404d80cb009611d423f8067095a2f8c0468bc080cf03140908067011a2efa033c76d1779012e0c980cb083e026c014800902f602b402584ad0321012e014809b009602c416a8067095a2eaa033c4ad004600240bd80cb0192019c025809b00522f8c5e9808d01662f043a78420815b012c04d80290159019e025809b005200242568bee8097032c004817b013600a40c98121147600240bd80cb0242008c014809b016203b402582d5175200240bd80b7018a2384033843302e9032e04d8029019612a42568bda819700240bd882b013600a42e540b1833e026c014879b0052067c04d800902f620ac5da409b85b6067c256810b0196156c616847f188a1014266874f2262064c04d8a57233a2ffa04dc7872262008c004817b01960a5c59280b1005203140c98a571fd24afc30f8c4507f2026c563410b81960024415817a8197032c1688bfc8197042c004817b00461e4462e80c5016e0c94065860111c217dc8cb80670b0206c47ae801518a2121432d839d24b5042e05882d1022a064c51f84a902162fda08ac1930f2202c4004817b0052008c05b80c5022e042c52b804b11c2019c21982dd1425042e004817b0dae317406285f70e7e091a058c4ad001205ec058819f10563182058c0090cf1026e10381148047008c0cc80b10046090c04d82db001205ec25784ad054103fe16d86748163008c0cc80230486026c25782db1399026e0c98023895a042c058802308aa026c51e92871475026e07f80b101360b6c08f409b81fe02c409284af0135049607f80b10f4d047e257895681ff12b407f410b895a02c418280ff8162008c22a80ff147a20ac51d40ff833e115416d8a551056295a058c4ad095e047c05880ff083e071416d810a823f02c407f81c505b611540cf8b7102422dba07fc1c501fe267c16d898f03ca267207fc45509522e344158b8a816312b425780b101fe029408f89ef08aa132c0a0411f816200240c240ff8162008c22a8009141226cc07f927f053503fe0048a068163008c22a819f0162029407f811f02421ce4622411f81fe02c40528023093e02940cf8455023e0494046878b048e309c95f847f0ef904960cf8c3e823f067c09a878b0e7503fe05880a50046115407f811f10561ce208fc0a508aa067c4158c4481ff0294011849f033e002425487108163067c0118455001203fc064811f0162048416d8bee8243031409240b1818a318462a858d0b92238405884fb07dd047e0cf80230012047c16d84a917b9047e00484a9189d03fe0cf8023001203fc08f408d818a023208fc00918bd03fe16d8bec813707944b0400980520022012c67f06450026012800901fe131c121809b0b76047c22a80c9099e039c20583cd20620f2c16a8ba481ff009407f813b08a903fe07f8009038a04842568a3c8243047c07f802501921154004824f02520b540be8777161204845d1417d962204845e6412997c60b543bb8baa823f03fc00481bd0f3503fe14280258052002407f874b0012009407f8543165d03fe00481bd176900960048243004628ec0118009004a02b62568bea804b008c0128009038a02b458983bf17a102b65538454804b00240de802317690026004823f0049002625782db001206f44e6402583a6002616d8455004a00240c980ac8013186c261816d0c9610448ba848508c60f541eb84470012019c29f924d11d902b60128455051a06f405685df030619fc3bb826d049e0ca407f40ad837a02b42598c4a815b06f462e8025051a06f434e81e6804b12b4012821f037a314c0648c5c804b06f46268455037a19dc1928025015a04a4628408da3420f5c66e848306ea0e2c046859f00cd045e08f811702f9074e93a81bd8d76067c120819f03ca066416081fb00521a1c1a184550192116c09d824f05a615740e9861303fe0e942d382f3038a06f45888bcd0afe2aa2179c2f31332260c18b896e85e70c6c18482d716c106f6343845505e603241a18a1f146e467c17d81bc864715743b341f383e61884163432180da053217dd1950aaa0bea18fc0f1006d0c2618d830909762d2218dc4bb15e10c2611381b904de40740ef8a471156305a07fc30908920c6c18f80ff23361b64185827d09662fda18fc2d117fd0c6e1688b1886130b4451f430185a226fa17cc2e725f90bce18a80c70a520d6a169c09d0956175215ec7370567043408889c6841b02749484129804611140f38d15064a23b410f812923aa4ad42c092d30a3608342f591dd09ce0b1a0f3c3d903cd03fe1688b5a81db031c2cc83232285032625680ff050a0324076802908aa28f425789b1033e2edc97a91310e2e04ec12781c5098a2c5207fc4ad019200a422a80ff033e0acc4158bb6856703fc06480ed005211d422a882b147a2fbc09a92f50e761b6c89886ad0e9e) (ReplayFast.packedGroup 6 0x80c749878506ad03060bb871d018203d2046c64705b2156c22b849280af178417e814c80ab0b740654049845a013c1ac8048809f0d1493e4049834a08b40cf80010092004c02a805700ee013c0f58294809f069401e82a500020d140cf8077045a09940788287044a174431f85350e5a013c22e81c10ac21914155847908860434250808c850f0a9413085d10eaa117475d4261847e12e410f422d84c2488a02bc049002602f402b8657034a000407a822d0b9e11d202bc049002602f402a81a5007a0004078826300ae08942d883f306f20e0421740578e5a16c41f94055834a00f40cc85a7068a067c11482b100aa015c8a182490a3e1afc2e7836705ea034c23d8e7f02ea12ec0854049833e000402482f7050e002c33180b70cae069414a8076854b173c2d0429585ba08fc25c82dd043d01de12784b90675012603b81a50332169c1a2819f00020b0c1628261025a1694181864b009218fc14a4049873a1cec18d400180920c4c47382a5084615c419f82610c7e000219fc4230ae207dc0cc82a507fe20141408313068a1b8c32d9059009e001419f400183d607dc14082a3108a0002211c63b11cd0d9631191d4854b0c4c47382810c4a0c4c14082a51f460d142b881f706ca108a26cc297099f12ec11f440d833e12ec0ba43398e560792197c52d20ad0af6366816702c23e5a159c2bd05662682088c0cb021a0442195c54d0e650ca6194816102d23a82194cfeb02ba3ae20bec17d201a0574772417d82c205a4754411f86520b4420640ff81fe05f419c811e81ff0cbc19580fe899b0b44219410f821e0cda214c5930851132e16d82d50841130e16a8432895f0b7c11f44ad85ba0ca2255c4bd091213f2236c1671d710d86236861906c1113683f908d089a3fda252c3630591127e2db813314c1114626c82df05ae2fca0bdc17b08a2069461b445188a205ec24f817b091a12d4643445198fe129464a817b0336298c22881a113c613f425d8c9288a305ec25e8c8d25ea1b7c3c682d5014a0b6c9538c1305be2df4065860908a112a616d80ca894b05ec26d866c893f06844f14111819604444fa4499807a10e2247c0550e49121601e831689070c0424284830196063c5a784bb050912160d0830089070a1424184b51681120e14284bb169e485416d8b22850b02b44aa819b050902b64c38485090625e41428489092212344c1897b130225fc09a80ad25e912162418979050a12144c086950cf6260c167898b25ea1b7c3c682db0cca25dc304853c890b120c4bc8285090a063c16d8976890b12cc4c440ad8cbe02b2241c1a505090cfe19f83130502108c15140cf819e05a40b38e9088ff04d409b8a4a88f700f40cf8125089f12ec1df4327834a1aec0cf832705a210cc25d8404864f37ac18981a508420b5c2ae82f283970d3c25c8282832f072c0cb4307818e16441f94177879e011c1c440cb864e032c0cd8a3a81970c9c0bb868b17d6032c25d89ae82ef032c4d7832702ee12d42468bd882ef032c4d78177096a2f620bbc32702ee078c5f04177864e032c4d7847b176a0c1c19681350d661b6436d86d50d5a12e45e484d517a205dc5df838f08ee113a23dc1a5064d002600491d288f300243bc4275801209d201ec009007911d60048ec888e30024538446380122ee222ec0091ed1116e0048d4088ab00243a1444980123082223c009160911060048a2e887700245cb44098012102221cc009197d10de0048a00886b00245b14433801226ea210c009174d107e0048c10883b0024602440d80122fea202c00918490fc60048c8487d7002453543d9801231221e6c009195d0f2e0048b44878b002465b43bf801225721d2c00914910e760048a388717002453a435f801231621a7c00918690d360048c288683002462b433b80122f1a19bc00917ad0cce0048bde865300245d9432780122f92191c00917cd0c6e0048be8862f00245a6430980122892182c00916790c060048b4a85f7002457642f380122aaa169c00915310b060048a8a856b002450d42a180122ae214dc00915850a5e0048af6850b00244c242838012272a136c009140509ae00489d6849f00244d64247801227ca121c00915f109060048ae6847f00244b8421f80122b720ffc00915e907ee0048ad083cf002420641e5801232920e9c0091945071600489ea837b002457241b38012266a0c8c009171d060e0048b9482fb00245b6417b801232420bac00913fd05060048cac82770024611412980122f3a092c00914ed04860048c76823f002462d411780123302085c009198503fe0048b9881c7002463a40cb801206845f240c98012316406580c90912314a064c00918b2032408b8bff0666111407180cb01fe30b435986db0d5a1074085411781fe30b420e800918b2032c26d8c61026a12640854115873e402a085c46f089d032e62e80090196295c62c868518c20cec0858c53188a03fc616838f0d66045409a85c4822b03fc616847718a6042e0048c590cf6317207fc55b18b903b60d9843104d5032e004819b18b103260cd8a56818b1934327801481631a0405880b3869a4422058c527258d02b6238838f089d026e28c82230ac5023600489d7096a31c2033c58d237248042799290809700245b6877514a500a63538bf70eca2fc423890be8047185c1a040098052)) (q (ReplayFast.packedGroup 6 0x72073c68301cd0636299818c8363018419741778a2e05da0c7c18f0079047604f811c832f03142f9418d80d2202c0f4418585be0b6c16a8a9e824713944fd40bb8a2e02ea00dc01b024505fe1b185a482eb0edc00e416f864600f416d835e82db12cc25d824682cb09d422382730581057e8fc84110de9057623e801c82af1a2c01e414788660b4412740fb81f60d940a5408fa50a4a441f7846707aa18a2045c08f0116002a0a2c66304d1050e009801b012904fe4ce818512bd04f62f88a8e82571b840b4815d1ff503b607681690e1504860ab812102b60594755410f849604d403540cf821e033a090cfd11f36057c74d411f94aa04d4628410f82b205840ae8e9c81db3bac0b08eaa815b12ec05640e9871e0072073c00123ba44b42018ad2816b15e405a8f1904763cea05ac239047a412a004c34b01ce066c0cc80091bde37dc0a2813f016a02f40a3835108b502d6073819b001237bc0c9819903960b5421984b9083d021e12882a680cb0a0c01e84bb019100d6043801c8053157403340098336016c2ae80090332066c22d400980120d2c014867305ee475a014c19b00b60d2c073800903f2154c31c80ec80130024014810f0336016c2a480e7003a0d2c01a867300ca488a01ac2bb057e447c16584eb01d900a6014819b00b6157403c85490d5100a6176834b0336016c073823515fe00240c6819302de102c33985b50b720bfc114810f053e157416480f501a2154c1ca8413223e491431e80e8801300d409e81430336016c08785dd003a064c0cc80e70aba02d407a9211017a00a41c28008816b066c02d855d021e066404c802900cd00d6087819b00b6064c0cc80e706960bb48d2811f00da025401a80b4823f0bb40878193234a066c02d85dd003a06642ae855300520e24004c0090941043e0cd855b00b502d6265811e806b07bc68d80ed0bde0a9c3508d2e80530d2c073805b006a00a4174831d11ea396c2da8251054e0c3414c80b703960b7c1304035850208d2014c34b02de184422d82512525007e1b5801d816a007c1a6801d006a30b200ec029003902d60d2802902ea12ec05a40c389760302014c1a1003e067c1a6401f803e0064061801f0342007416f855d15a9007e00f8c790052030a00fc01f0185038e203805a8187038c16f855d03f502d601e8120806b069400c8c2a80530b6c00c818f0195007e0d0801d897605d200cc0b50ca203040c78689003206942ae81a10956066c0a7911d006a17542ad835d0b0e16342be854903ae42dc1c1801d024e0b9417482bd164e282c228801f05be0b5c0148bf8803f030c08780f3019d006634480190c86197200cc651016a03040c7848d064a049c18c84910956066c0a7911d0d12154c2ae864323720e0c00f801908a204ac087c4c9021e030c50881371431030e09a8133156d007e32880b50182190c2ae8035091a154c248868923720e0c0c7911d0eaa0c6419284ab03360f0422881270186007c264812b85be023616e82d71739007e0a784a1063e03cc078810f011a10047e5801f1fa9043e4888f9a818712e40ba40b58d12030c2c3857d0362038408785490c8602d432e828905ca0b0c162807900ad043e061803d0d12135424a81cd06a503860cd803c818700d434485d4806b00d401e406780ce0b7c256406785360b6c17940098012043c12740358aba1734334817f032e1a248a882e505ce18dc10992830a920e9c2f580150aca156c0eb84d500ce462c349812b095649940c7911d0eaa13043ad85a70ca2049c0a782bd018600d4264822b08ee0384104844c806b282c250831f006a04d4099808d17f22c7448e8b60806b3e7c01a8f988187063c093911d06ae05b4061820f1f29065e2e686430cd105b60cd8a5c81872b3c5488acd15ae2a0c061827102da486c55e41838cd200f20bfc5f50b4505d61358175034a27020bac17513b20b540b6826b0336274c4ac80a505b6264416f89a309c225a20bac26b05aa136c0b6c17502da2fc20bac1a5083905b620e82db173e063c60484bb034226da0a0c71d0a42009c8c183d5070d04ee25180c0822f06f409481b90609030602d803d080a157416b829681131a5c02dc0c100b604ec16a834080b70704044817500b6064c1c540898976126202dc0c102fe069c0608341065a106c0a08117078a4bd402d913105be182438b81ff03e2022418084c50305045e0b681170236060c05281d282db0c740b682810692491c317870f24460b142a0822d0ade01e410081db032e0a8a060c03d0181070624c840d01960b6c1a040c1833e05d425d8438811b117c027c135026e2912024c49f0b6e303a000c1a50002066404680c1009e0124304861d0c460704199831b1b661e7a0e0c19f05ba133a060c39d05ba0ad2046c199033e013c227808d033e013c8bb84bb04d902360f5912c809f00f4024804f052e066409291770c3a042a027c03d00020b741914049834a00f402492cb033e000402783230976093a027c03d009d015616e823e809f0b7426c4049868a067c000804906b606941738319058607ac26c804f05ba01da027c34500920d6c17382c303f2000402a85b50596000402a855b009206941a2835b05ce0b1416181f9000208b402781eb04c601542da821d011a067c09392f30c8617342a980c107e603cc20782150436) (ReplayFast.packedGroup 6 0x93a02ac69700ca1754473819f00aa0b7425a8077066e176413d40c3814a1a5c014855d086a0b4c47380cc814b00a42ae80a505ae0b4a052c69700ca00a42ae82ad1f5e00240a78471013a154c11f80d305ae0ad412181870db61ab4168834705e6090409d8313148217fc1778b82813b154c2ad80290aba002417d8191013a118c0a78faf0892077c078823e813b00a40c8855d05f61a5c25188e703aa0f2c138833280cb0304032869700521574004833d09460db4473819f00aa0274052926b06c605fc8ab80d50ab618f425280c281ab00f418b80ad01c1030e207855d007a035408680c3037212ec14b40d58052157407f81ec81873eb40b48e92814b0cf41b6809d0c42067c34b88e720aa4c6c15f801b0c7a033a04ec2e705f2100c161406580521574060833d06da188c17382f90586052482a4029801200a403285070216046c0d340658aba019c00080c080af0b5c210402980ae037c2ae8029014a042a014c09d0052015c06f800100ca065c06a82810aba0c740fe4029800200a204ec05701be030c071810b0a0e0272071c057024a16d42ae800104a2019a061c0c30002038a092c63f0ba9038e14680288187157413540a58a0e09ac04ec00908c61084094831b0666087c30586db0d5a156c071405780ae030408540898186015202bc27303f2000495980650aba049402b85d9013a12dc044405780024acc0328125014a09cc0fb81f9068a15cc2ae8009030a194c25b84b30bc60fc40da809d0512015c31c418580121e0c6848224824b00049598065030a0004959827303f201942ec809d024909ce13986210b7208ba139c34504e6154c2e6851c84e7185c8ef40c18182092e0cf8196843f0024210919d0739001e2b980070a261a4413480f50a960aa210ec03d06460a5c1388484817f14c405f80f4814b029416f824281af0b7c06b41e584963b540eb90a082df429c1cf824a824b12dc1a7410b88b602962ae805a80cb00f4064810b03ca0194004803d024a0b5416f8405014a0a5c270843a80cb00f40b7400980120194060421381e6138a107c213041d07ce0f881751d6a08247614199833209f20dec1f103a605d476c419983e205d476f4193837a09ca0b2c3cf07a21354079849707d903fe13782f281c3066418440cd85ba07b2044c2df043d002610e8199001101960c9819680130024070805b003201940c98089019a157416082d307fa090a070c05b00ca064c066820702ca03fc033406583260192066c05b0032038414e819300aa03340f984bb06bd07ce00c82db16ca0c8a066c29d0bb21644063858f019a416c271829903e5065e25d805482db33c40cb40e181c2064c0b640e18326015407084b507990a162bd8699015d061625983d8811b06140464283950a007c54442298e4e02ce059822902ea074c86040b3a1fe435c0e090f0815314d42b18fdd240a02a4059427d84fa4342139c27321a9095e2b382570a5a16b2034c069072d07360e690cb1db6076c85e41cd850608040e690e485073b8c0e58eea84fb3bbc1009102816720640598cc484eb458c763426d82ea07ec77e84d31de5097e528813317f1096e0e981751db23a5c936815b1d4d089e1138ef2849f403480881d71d59089e0eb90f0838b1a2c8c941bd837a07040eb8ee0837b3ba40fd90c883671e5416f82d512c9051e2888239042a126a06dc25b2132429c0fd8ed481af0ad40de8243014a0b4a044c0550976079202ac147007a10dc044828500aa035c12780db0bfe05b202ac05509860a0a071c0e903de114a044c055050602241368147001206cc1fe81c48113035c127808901c610ca10ec4c70b36016a0a3c055034d035e02a82db0505022602a82d50505015604481b300aa093c283805a80ab0154266408980aa10cc044824f04fa051c142833103320efc18586d904e9022606b80891481035e0cc83bf028e0a14113805508660cc401e8437043a0d0c136919d0db21b7417186ff038a035c2d5825f05c1051e0a3813b00b5051e02a814684eb466c0e2405580b60cf434b8a41049e157402a42739de20734877427184de06e40c4426b85a20b741504265897a12247b9426385223f5a130c133045502360468ab105a22a820aad13502aa10fa12dc25b03e205d4767425b9da6080484b424b84963b4c0ed909e8497074c0f88ed083630fe429681b104b61dfa0c4c1891d66092c0b49032831306241e7902d01e203cc7af82611e29021603183f704260212130c20303121c341e4902e8313092c8198189205e074c101425d897a45d20c4c203049640cc0ba8189205909668338464842746ec109417982f24132125c6452075077e0ef80351d45091e32182ef03f908fe11f824704b209547fc42479ea6095c7ac423f9fe23ffc12d8f5484771ae40654235844e1494380825c845b218c1f6413b8d2e0c5452082f12226069409d819f16c908ae53683eb003206844ad84bb14dd08a687381cb2199089616f82b4843b0c44187828481ff12bc01e9249004a03fc1aa87170f0e12ec21d8339021506de0e881b703a602d2109c3a90811083e1d48392810b0ea41c8401d810a0072100c3bb003907fe200801c83f70ee400e4083810600720f8c3bd003907be23b801c83b70ed400e41d7876600720e9c3b1003907361d7801c83970eb400e41c18756))) (q (q (ReplayFast.packedGroup 6 0x884212930d2062059437981cd0292085405c8282808b006c0d8803901e602ac01d802d007e075402290bf03e60f7c17581472091011600d81b1007203cc055803b005a00fc006806d03aa07041fb907905d60884212930d208208e410a80a480773e047c281c11f1100b600d803901e602ac01f802d012e00ea01fcf3f1e66070479c402d80720034016855d059100ee01c80f30156075400d803b09be135c299852d21ca42fc79c90f307be1734114823d050900ee01c80f30156075412a8061001a06c400d805b007600fc85f8f3907be11540ec85cd045208f4360820704120b240229048807f01b40e083f71e661ca47d482ad040e050c0a5403b807203cc05581d504aa006c872803b01ee050c1038aba8077006c01c80f30156439479f81d504aa0184006806d00b60c840a58445055a06340f483fb0de2440435285cd0452054c057400d807203cc05581d50362006c00690cb1e7e3e2480890e50076025c031803f210a0954299805f025e04c40e1405f835a13dc27786f70d9207a409980d8807f497c02181591fa1003601c80f3015607540d8801b007e3e047999007217e025c1fb805f20f201bc1758221261a497c8208253005a010c0d5800d01f23f1a02fc3f700c6095439480dd026e1b2c3988068807f00e407980ab03aa06c400d81c11f0a3ce4806809700760f7c02f81591f9a010c92f907f035a095422a81d90b9a08a405786bd0d8e4ab42824039837a00fc1cf401d803607f40dd80f3021606f406185390ba617444869123032e458c9368467003a081c19585db0106066200ec01b03fa03bc0dd810b0186174407981bd0ba6458c514819701b60c1c59481ed003a087a00dc01b015603cc0e2810c803700e410381bd003605d40e580d5013208740b08114813306f40d3809902ce3f2a00dc1bd01e607f401c805500b6067c00d409582ce3f1200dc207037a050c0e680d50336078438481250bfe10f400d809483c307bc0ae8c83193207240ff8fc502b6401201cc05b007205d40e981e10156067c0de821d02c2400a10ec55d0399067e0de80d50aba066c0d38143033e36e20f0c039038b07c40ba80f3037a1bb403d81c50a463a9a0e2c0f3037a08740bc4039807203cc08641bb81e604e61cf81bc821b06f429c8055043a00fc1d08a21209a048201cc0ab03aa00e479b81cb1e6102ae0d880f5007e09fa01cc1b101ea04e403782eb0442080c9868095007208e4129804304ee1c14352916d06f606ec7bf8fc5012e043405541b181e206f401f862c8273057407a81b120ee3dfc09c802d0072080c11182c902c2401209cc255012e018409c82030472016426e90cd0b9a433a09cc2551e42088c0228237059209dc80281390e0506c60e5803b0362080c7908223008a1c9c11b82c920fa3e0c805809704aa04e43818276836300ec11c85af0a221b9c375870722de09dc1b981e107c61734114408381b608940e290791dba436404181b10a1a3e040778f32844b1114775908501da1c8c2309104838b07ec7638ef503620aac747401d803a01620cbd0d7038a43fa01fc0d5007e087429c864707461c9c02a80cf209a45aa01fc63f032d007600e803f1db9087e1018f6720be40940d8905c843b0e7c09dc1850c7e04ea10cc01f1485083e80481c1202508361ef849a84173eac09041df83de07640f780e921c907560ef81d483fb0fcc1f685d3092e030a0e6c05b094906f60e681bd039a07f476e81c11dc907f60e681d703f642fa0fcc29304c507ce393907e83db036c38a81f31ef1071e654873b14d105ce0b99140830f06d40e3818683c7042c2e980c2833309f40cc8ef703f6436a0efc1df03a605d484a41dfa13e072c84b41d5a142429c0e0909882cb080c0e090488013059400440a9815200220e2c26d001106e60e28008836b4c8400441a784b200220d2c4650011068612e8008833f0994004415582aa00220cdd0670011065e34f8008832b12ac004419186c20022058c0b1001106261678008830f1204004418583c600220bfc4db001105262bb80088277140c00441298eb60022092d2390011046e9838008822f4c04004410b897a002207fc48d0011039e245800881c7122400440e1890e002206fc4910011035e25f800881ab1a5400440cd89820022061c4d5001103062688008815b05ec0ff8c42814b02e4543409d801212f40f1863b02bd022688b910f03a643ea03bc1a50011019e1fa852b041d0196361800880b7066c004405780120834225405583420022025cd9b02d236ea01ec4d3001100a632280ce8013002402d4025805200940c4402984360652012c20b04323b02004c03d0aba019c01e810b00520094014803d0aba002406b804a807b157401e80e7064d00f634b803d033e239c044403d80ca00f425182dd00ad00f6014803d00aa092c21d40558aa615740ea806500ee015404e85530aba075410e8077033e02b204ec26f04e2062418d8235022d01de004839d0052110403285530aba075413880e080ab04b402a8583018101962ae803d00c901562ae803d00aa0196125829680ab030c0528065013a154c03b813500a901de34b855d00120e9425188e703aa0384138839c80ab01942ad80c3014a02740f780290aba002402a814f1f5e08fc31686970ab61574135842101e204ec1898a41048e) (ReplayFast.packedGroup 6 0x77c27c85c70862047c32b814f049d009e0008517000a07bc03b80f5014602a42b181df0a763de4560401d8002001407a918d037201dc0648011013a01542ae839f097627144b380e903de00d47724011813a001400080f500aa46340dc839f00220354091401b81aa0042009c1e502dd004600991071df2075c87a4005a2420012006c537004d00160008517001a016c002801107120d8c00d401181de000402d800d000a004400e802d0036000428b814f066a08bc29d81eb0ac6176402b402d81de000402d800d000a004400e8537005a01cc0a791d5029a0cd41a282bf082a099c21f8231004d00b6006801b81da074c0be401780d60222009c01303e2076c87740139dd2074c77840118a2e0e1c05d801306c6082c0f881d31d32056c75440058002145c077805b021600440a481b5082214dc03980c5000a129c04f8031002e004c1bf91e503160afc08e401782161044253809f00e6196c0a0801702a90046000851701de016c8c58389003a004400d928507de01940d283d50a6e479401384170029006e08580010186145c1c4828f00b6078c31d846923ca1ac437c822e801b03bc02a805b0002006c77591211dca145c016802f23160e2400e80511dea3a741fa800d03c60e32017c09d005b00b400080bb00b6145c1c383630052006c77c402da242006c077805500b601dc00e8ee51dd63bd41fa800d005a310c64f89ed14d212d409a8c9b1d5a01cc8ea814d05b6105411d402d8ba63be2006c3db20b6003200ec01d0ba2173494880c2803b14d4016818907de0f542e0401ba242015402d80010036075c00e908500ea03b40b180391fa10076077801b03ae00cc2f482030002429c017801d0a2e015402d81dd0352441401d8073007e058c7e8403f83ea05248ea403b849e048415c82af0a1e440a019c0010036075c853802f003a03bc79f805d00b645c48c49085007643fc1f780330a1a0f54072922f220100ee00d81d700020a3c8b88e4f1ca20f940d0803b078e13fc20a820a807703048834033a312421400091711e7e429c28b90ff07de416c28683d501d644040588c64805f393c10b82110406421403a8278803b006c0eb80ef003a01dc2ae81d721fe3cfc853805d000200bc8b88053252241b406190850ba21434880402f83ae429c79f90ff047a00bc12682031502142c02c825320da421429982d5006500762e991068037439400d8227003a174c87a401da1ca006c11380ef1e724284000805500b600d400e9049047200b487986ef20fe01d40be81631f9a00e60fa91d501f60522016c18923790076872801b044e38ec71c805b000245c414783e5034205f40b1807323aa3f3200dc0ef1e724284872857307c208f400d817b07de0f5400e918920fe0dbc87985350312170200ec57321423ce411e824d0905006e850857301de3ce4017800100b6006c2e880c3252245c494a9049002200d41298058803715cc06a85d4801b3bac76a8ef31dea3b942b3852b07ea079c39e876304ae16b47638253107500060068001003603c4393803a80370034000801b1f023e240fd8e8e803744840de400d801a006c29c802d05560072016c7270037003400081bd01e23e0c0e58f7e801b00040ba81f1001a06f48908e8c801b074c0ba800101e21c9c7be400180721c9c01c800d0082026c01f801b000207540169041217e08241fb85331f521d72016c1d500720034020809b007e006c00081c102ca08240168826808300fc00d800103ba034c00685390a6a09a451481d9170d00fe00d800103ba034c8538255007e14e429a90e504d244041fd8040807f006c85390cb001a00e4000809b0406011401f90e4808b1c9c01c40418aa21c4c54a403f8de6175a01cc0d3007206f407a8139027605e43764039819e49b40de401b81a6006c07a801d02ea07c412d81bd00720584753401d837a03d400e80ed007314e4510813b242100760de926d0241006e00d801d012a072c00d801d02ce1c9c7e5401d80361c9c0b0801d200a072c805401d8086016c02a91a523e6061431d8148803705d40e9801b00861c9c0b0900300b601548d291f30d5e169200dc1d302ea05840b38f9924da3f0a000c0d30036000400e803902ea074c83a827f0276015401f81671f6500fe02191a502c23fca01cc01d20ee072c83e827f027601540b38fb5008646940b08ff4803b007483b82011d8900760ba81f11d85000600091630379000600e8175001a01bc175815d007214ec110842524be158c0a1930d000201042758515091e021c221805502223edc7d38f07047200fa01cc04324bd007600e815d007100fe59082df151100e6175806f001a14ec110925f0ac604240a180410086145424781d108862d0200ec1bd01ea1d0409d80ed02ce05a49088e9a8037006c333801b003a07ec3938274805b144411c820c803b006c8b19078803700340de81d5003a006c83c91890a76088492f90410ac6042403b80410e4a0fcc0598153036e00fc58f83dd014d006e00e81bd03aa00340e0907f231214ec110925f0ac6042403b80410086145439283f302a602d400d401d837a075400690cb210a462429d822124be05942b1810900ee010402184270a2a1c941f981530037110c14183dd163d003600d801d036200e407980ab03aa0034036803b005a0114865908505d6)) (q (ReplayFast.packedGroup 6 0x18c496c4009896a01dc004801b000a0dd40038c4a80230654064400f8216006c07983e7096207dc03f400985be006c0028375000e003425a8ae8800b448c00d80090dd2006c1f980f3000a004408d92dd02f201ec0144009800a006c1f980f300220154093800d0012003c00992dc801f006c1cd85a90179002603b808c800b006c08d863f08d5000600180010792000400483cf01e203cc048809300aa016c03b801d003e00841ef8017034600640028445001e0052010c0010122015402d9107000a059c0078fd8803f0004079809100aa016c7a3800502ce003c785401d80020f3c048805500b6437c0028167001e3f2200cc0f100b6068c002816723e63f647a783f71f9d005e56c82df185d00560b38fc91fb23f3c7858f4f07be0212007d1f3030a4692002c16120260054804800f0ea60012007c017001e403c0e98018801f005c00a90090dda0e7c0078185252d00660019016802f0054804837502ee3abc1e1900f00ba000c06180cd01ae0f6c033901b00324a440778f5b07ee001c0e34015800a005400083c9000a03cc78880f11eb61c348074015800a0da41e88727002d003600185610001002e00d801d000600540088379040e185432783d50046007c085800d004210641028079016e002a00fc023003a000c00a801b0022081c28b854f003e1cd402d802725c600940954027881e086c10a846d1d25009610a83288047007400180150036004410385170a9e007c39a8024803f031c00f401d8036008c079801c80470f3c0bb80ff00010086006863b08d1005600d8015078600761f683d50c29005600d83c30a7200741038557002a448c2b58569004201f438d81bf0e5d00863938024803f00542cb8efe803b081c00d85390786146400a83d5045a448a00dc003000100461e981bc800f000c2ad8000800b012c001c0e301be0e7c3228011000a016c00184a50325000e322800501c6037c1cf80110326000c02d801101c60c84079810302020fb41ea802a800b037c00d80e30c8a18f43218003002201dc07f805500b600741f683f3093a0f5428980f1003e1094002818f170a09ec00a859d0aa214d405f8143032205140e4839f002e05640878fde800b001c002808c803f0b1c0118458803b03cc00dc0e301be0e7c32280110325000e06f80e3073e004406f80030c8a005c322863d0c86004406f80ff00aa00740c9801f024e006c82691fb00860724111855d0aa200840b880fd05fa4aac0b685a101a2120c8718f35047a427200fc1591f91007602d80e3003a0154322863d0c86000c06f80ff004e0be432e802d003e12d44ef402d93e212ec65540278092007c1308c1a803b037c07f8135026e007402d82190455007609a801d0c7a000c00882c700b6191406f80ff0456007c16f81930442285a00ec05b0c8a18f4321800300ee03fc01381350ec20be432e801d14ad009e322863d0c86000c03b80e301fe097c62382f90cba12cc629401d826a12cc115401b81fe063c08b81268007004406f803d0326038c02d814f025a037c07881cd064247cc080800304460fa2001c0f300aa00f400d8223010205fc008807701be03fc23786430c7a08842ae92310586488c08882e5049205ac001865d02321b3c0569131020e406425d86708037088c07180370c8615740fc80ca8023016c07f878902ee00f40088370803314d49164017841e403a008c0e306c6037c07f9296801b042c07080c2800f015409340058ab20fb424e83d707aa022c082828b0599000e7db81c11f71000600280030a6a00043a98007031245940bb84f90425001e2e685d1003a030a001c001000a016c001800723e609fc023925f03120034008801704d2006c03580770032022200dc0050002011c92f8003001a004400b826904fe006a00cc63b058e00640ef875116d100665b082d516d5005e078800480230014078800500b6000c00391f3002100360008005008e497c07880d5039e000400281770ea6035415b80550aba1764023925f01e209a400c8077036612ec0c080c8800f000400281770ea6001c24a843f001a005c06a85ed056d005e002800102ee001c24a843f001a009c06b800304fe011c92f863f00ee03c435c801703de077c5148b5305b62da2013c001000a011c92f80f104d100360038001000a1d4c00685cd003b03cc948400d8a6a00040028753000e035c24b91651e2d001e00380050002030c079800d0a2e18ec001805b02ee10541908413085a127402380f100ee497c16382a7011a022c05082330599001e00280010ea6030c079800d250a174c001805b02ee1054190842d01e209fc790822302260914319800700222e4400dc1df170d00460028001008e497c5148161047d0036000800502ee10fc31f80c280070014000810b0ea605dc02d8071082206bc00181a10022057c95e83d5001900460858071008e05cc0c3865b22bd0016000800501ea01340089296802701ec0674011813a0e7c00d809d073e000400280f5009a4a541be80110312016c0f780130a6a02a427c85c70862195c0a7847f049d004e008800503de02741cf8013003a000407a804d252a0df48c681b9018e015402d81df004e09a429d856303d6053c027824e804f041c25d87571711007603b801d1886004400281ef0002062404e805b00ee145c1cf80270aa2) (q (ReplayFast.packedGroup 3 0x16340c784a8800f003400382df09762bea000c18f02ae049c0008f088013001400d80e706ea04f4214858b000203cc32a819c800b000c0038055003600141ba800913ea0024003805500b6257c00484b3000e0154502800506d2006c1ba80090966003c00880070306063c2f1801725ea11cc00a401780aa27ea00ac0550db21d14088842a802301dc02a805b12ae03244e4812908e627443cf86d90e8a060c0c785e3056610aa007c4b300ee00442598009000e015400781291409003e004800700aa016c09f800f0e91004e00389cc801f02dc00d800506ee0de4009865b01de0e64062800e8027416c1f7865b011e) (ReplayFast.packedGroup 2 0x6c2ad800100aa01dc4e6800d02a1000600084b902f5000600280770002032425d80068003000c00480550001001e002807700aa004a002c01b0ab6001402a801b000e15844b982d50016176427a4007800a01544fa800500aa0b6c065818f09662812002c005000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31091 : (runProg 6 (evenMask 217) (s31091,get4 s31091 0) p31091).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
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
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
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
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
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
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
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
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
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
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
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
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h28 h46 h56 h64 h72 h76 h80 h88 h103 h104 h116 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u92 := (R u28 Z1413 28)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u46 (R u45 Z2297 45) 46)
  have u41 := (R u46 (R u45 Z2298 45) 46)
  have u37 := (R u46 (R u45 Z2299 45) 46)
  have u61 := (R u46 (R u45 Z2300 45) 46)
  have u13 := (R u46 (R u45 Z2301 45) 46)
  have u110 := (R u46 Z2329 46)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s31091 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4238 u56 56),(R Z7341 u88 88),(R u1 Z3 1)⟩,⟨Z985,Z5185,Z985,Z985⟩,⟨Z2031,(R Z5664 u103 103),Z2031,Z2031⟩,⟨Z2989,(R Z6468 u88 88),Z2989,Z2989⟩⟩,⟨⟨Z141,Z4443,Z7602,Z141⟩,⟨(R u93 Z1281 93),Z5316,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2269,(R Z5794 u103 103),Z2269,Z2269⟩,⟨(R u124 Z3296 124),Z6692,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4606 u56 56),(R Z7799 u104 104),(R u65 Z446 65)⟩,⟨(R u93 Z1498 93),Z5422,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2519 113),Z6030,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3542,Z6887,Z3542,Z3542⟩⟩,⟨⟨(R (R (R Z746 u13 13) u16 16) u47 47),Z5095,(R (R (R Z746 u13 13) u16 16) u47 47),(R (R (R Z746 u13 13) u16 16) u47 47)⟩,⟨Z1757,Z5558,Z1757,Z1757⟩,⟨Z2768,Z6224,Z2768,Z2768⟩,⟨Z3868,Z7130,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4284 u103 103),Z7492,(R u65 Z28 65)⟩,⟨(R u116 Z1025 116),Z5211,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u46 Z2147 46),Z5693,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u124 Z3034 124),Z6544,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z244,Z4476,(R Z7653 u88 88),Z244⟩,⟨(R Z1354 u92 92),Z5341,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u109 Z2324 109),(R Z5826 u103 103),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3319,Z6765,Z3319,Z3319⟩⟩,⟨⟨Z505,(R Z4644 u103 103),Z505,Z505⟩,⟨(R u93 Z1534 93),Z5457,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2556 113),Z6082,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3632,Z6957,Z3632,Z3632⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z5116,(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨(R Z1813 u103 103),Z5589,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2784,Z6268,Z2784,Z2784⟩,⟨Z4138,(R Z7187 u64 64),Z4138,Z4138⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4327,Z7524,(R u65 Z62 65)⟩,⟨Z1117,Z5248,Z1117,Z1117⟩,⟨(R Z2187 u110 110),(R Z5727 u103 103),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u124 Z3090 124),Z6586,(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R u72 Z286 72),Z4526,Z7736,(R u72 Z286 72)⟩,⟨(R Z1407 u92 92),(R Z5365 u103 103),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 Z2412 109),(R Z5865 u56 56),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3375,(R Z6806 u88 88),Z3375,Z3375⟩⟩,⟨⟨Z554,(R Z4696 u56 56),Z554,Z554⟩,⟨(R u93 Z1582 93),(R Z5490 u56 56),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2614 113),(R Z6122 u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3691,(R Z7011 u104 104),Z3691,Z3691⟩⟩,⟨⟨Z907,Z5138,Z907,Z907⟩,⟨Z1846,Z5615,Z1846,Z1846⟩,⟨(R Z2834 u103 103),Z6384,(R Z2834 u103 103),(R Z2834 u103 103)⟩,⟨Z4162,(R (R Z7237 u64 64) u88 88),Z4162,Z4162⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4384,Z7550,(R u1 Z100 1)⟩,⟨Z1187,Z5279,Z1187,Z1187⟩,⟨Z2235,Z5752,Z2235,Z2235⟩,⟨(R Z3209 u110 110),(R (R Z6628 u64 64) u104 104),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R Z325 u8 8),Z4564,Z7761,(R Z325 u8 8)⟩,⟨(R (R u28 Z1435 28) u60 60),Z5388,(R (R u28 Z1435 28) u60 60),(R (R u28 Z1435 28) u60 60)⟩,⟨(R u49 Z2496 49),Z5994,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3467,(R Z6847 u64 64),Z3467,Z3467⟩⟩,⟨⟨(R u28 (R u12 Z575 12) 28),Z5071,(R u28 (R u12 Z575 12) 28),(R u28 (R u12 Z575 12) 28)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5526,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u124 (R u116 Z2674 116) 124),Z6178,(R u124 (R u116 Z2674 116) 124),(R u124 (R u116 Z2674 116) 124)⟩,⟨Z3817,Z7085,Z3817,Z3817⟩⟩,⟨⟨Z957,Z5160,Z957,Z957⟩,⟨Z1940,(R Z5639 u56 56),Z1940,Z1940⟩,⟨Z2942,Z6424,Z2942,Z2942⟩,⟨Z4187,Z7307,Z4187,Z4187⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4254,(R Z7361 u64 64),(R u1 Z12 1)⟩,⟨Z990,Z5192,Z990,Z990⟩,⟨(R Z2052 u8 8),Z5670,(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨Z2999,(R Z6480 u88 88),Z2999,Z2999⟩⟩,⟨⟨(R Z164 u8 8),Z4452,(R (R Z7611 u64 64) u104 104),(R Z164 u8 8)⟩,⟨(R u93 Z1293 93),Z5320,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u124 Z2274 124),Z5800,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u124 Z3301 124),(R Z6708 u64 64),(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩,⟨⟨(R u12 Z460 12),Z4615,(R Z7810 u104 104),(R u12 Z460 12)⟩,⟨(R u29 Z1504 29),Z5431,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2528 49),Z6046,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3550,Z6910,Z3550,Z3550⟩⟩,⟨⟨(R u80 Z755 80),Z5100,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1762,(R Z5564 u103 103),Z1762,Z1762⟩,⟨Z2772,Z6238,Z2772,Z2772⟩,⟨Z3881,(R Z7145 u104 104),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4294,Z7498,(R u65 Z32 65)⟩,⟨(R u93 Z1070 93),Z5224,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2156,Z5712,Z2156,Z2156⟩,⟨Z3041,Z6556,Z3041,Z3041⟩⟩,⟨⟨Z267,Z4494,(R (R Z7662 u88 88) u104 104),Z267⟩,⟨Z1358,Z5346,Z1358,Z1358⟩,⟨(R u46 (R u45 Z2330 45) 46),(R (R Z5834 u56 56) u103 103),(R u46 (R u45 Z2330 45) 46),(R u46 (R u45 Z2330 45) 46)⟩,⟨Z3326,Z6770,Z3326,Z3326⟩⟩,⟨⟨(R Z509 u76 76),(R Z4659 u56 56),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1553,(R Z5465 u103 103),Z1553,Z1553⟩,⟨(R u49 Z2586 49),Z6090,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3639,(R Z6975 u88 88),Z3639,Z3639⟩⟩,⟨⟨Z830,Z5120,Z830,Z830⟩,⟨Z1818,(R Z5594 u56 56),Z1818,Z1818⟩,⟨Z2805,Z6288,Z2805,Z2805⟩,⟨Z4144,Z7206,Z4144,Z4144⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4338 u103 103),Z7532,(R u65 Z66 65)⟩,⟨(R Z1142 u88 88),Z5253,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2198,Z5733,Z2198,Z2198⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6596,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z290,Z4536,(R Z7740 u64 64),Z290⟩,⟨(R Z1411 u92 92),Z5373,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R Z2433 u103 103),Z5958,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3384,Z6813,Z3384,Z3384⟩⟩,⟨⟨Z558,(R Z4714 u56 56),Z558,Z558⟩,⟨(R u93 Z1592 93),Z5497,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u124 (R u116 Z2659 116) 124),Z6134,(R u124 (R u116 Z2659 116) 124),(R u124 (R u116 Z2659 116) 124)⟩,⟨Z3722,Z7029,Z3722,Z3722⟩⟩,⟨⟨Z923,Z5142,Z923,Z923⟩,⟨(R u116 Z1854 116),(R Z5621 u56 56),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R Z2838 u103 103),Z6396,(R Z2838 u103 103),(R Z2838 u103 103)⟩,⟨Z4167,(R Z7256 u64 64),Z4167,Z4167⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4392 u103 103),(R Z7565 u64 64),(R u1 Z104 1)⟩,⟨(R Z1197 u88 88),(R (R Z5288 u56 56) u103 103),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2239,(R Z5762 u103 103),Z2239,Z2239⟩,⟨(R (R Z3237 u47 47) u61 61),Z6640,(R (R Z3237 u47 47) u61 61),(R (R Z3237 u47 47) u61 61)⟩⟩,⟨⟨Z343,Z4582,(R Z7772 u104 104),Z343⟩,⟨(R u93 Z1486 93),(R Z5399 u56 56),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2506 113),Z6002,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3493,(R Z6855 u64 64),Z3493,Z3493⟩⟩,⟨⟨(R u28 (R u12 Z585 12) 28),Z5078,(R u28 (R u12 Z585 12) 28),(R u28 (R u12 Z585 12) 28)⟩,⟨Z1712,(R Z5534 u103 103),Z1712,Z1712⟩,⟨(R u113 Z2708 113),(R Z6186 u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3824,Z7091,Z3824,Z3824⟩⟩,⟨⟨Z962,(R Z5165 u103 103),Z962,Z962⟩,⟨Z1969,Z5646,Z1969,Z1969⟩,⟨(R Z2970 u60 60),Z6436,(R Z2970 u60 60),(R Z2970 u60 60)⟩,⟨Z4202,(R Z7312 u104 104),Z4202,Z4202⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4262,(R Z7370 u104 104),(R u65 Z20 65)⟩,⟨Z995,Z5196,Z995,Z995⟩,⟨(R u109 Z2110 109),Z5675,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z3024 u60 60),(R Z6488 u88 88),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨(R u72 Z180 72),Z4462,Z7625,(R u72 Z180 72)⟩,⟨(R u28 Z1321 28),Z5330,(R u28 Z1321 28),(R u28 Z1321 28)⟩,⟨(R u124 Z2285 124),(R Z5807 u56 56),(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨Z3305,Z6748,Z3305,Z3305⟩⟩,⟨⟨(R u12 Z475 12),Z4620,(R (R Z7816 u64 64) u104 104),(R u12 Z475 12)⟩,⟨(R u29 Z1510 29),Z5437,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2532 49),(R Z6054 u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3589,(R Z6931 u64 64),Z3589,Z3589⟩⟩,⟨⟨Z776,Z5105,Z776,Z776⟩,⟨Z1787,(R Z5573 u56 56),Z1787,Z1787⟩,⟨Z2776,(R Z6248 u88 88),Z2776,Z2776⟩,⟨Z4122,Z7165,Z4122,Z4122⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4306,(R (R Z7504 u88 88) u104 104),(R u1 Z37 1)⟩,⟨(R u93 Z1083 93),(R Z5231 u56 56),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2172,Z5718,Z2172,Z2172⟩,⟨Z3045,(R Z6566 u64 64),Z3045,Z3045⟩⟩,⟨⟨(R Z273 u8 8),Z4506,(R Z7669 u88 88),(R Z273 u8 8)⟩,⟨(R u28 Z1368 28),Z5352,(R u28 Z1368 28),(R u28 Z1368 28)⟩,⟨(R u46 (R u45 Z2334 45) 46),(R Z5848 u56 56),(R u46 (R u45 Z2334 45) 46),(R u46 (R u45 Z2334 45) 46)⟩,⟨Z3339,Z6793,Z3339,Z3339⟩⟩,⟨⟨(R u12 Z515 12),Z4671,(R u12 Z515 12),(R u12 Z515 12)⟩,⟨(R u29 Z1564 29),(R Z5473 u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2590 49),(R Z6100 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3645,(R Z6993 u104 104),Z3645,Z3645⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5125,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1823,Z5601,Z1823,Z1823⟩,⟨(R Z2812 u56 56),(R Z6356 u88 88),(R Z2812 u56 56),(R Z2812 u56 56)⟩,⟨Z4150,(R Z7214 u64 64),Z4150,Z4150⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4350,Z7537,(R u65 Z70 65)⟩,⟨(R Z1147 u88 88),Z5262,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R (R Z2212 u41 41) u47 47),(R Z5739 u56 56),(R (R Z2212 u41 41) u47 47),(R (R Z2212 u41 41) u47 47)⟩,⟨Z3158,(R Z6604 u104 104),Z3158,Z3158⟩⟩,⟨⟨Z298,Z4546,(R Z7745 u104 104),Z298⟩,⟨(R u28 (R u12 Z1416 12) 28),Z5377,(R u28 (R u12 Z1416 12) 28),(R u28 (R u12 Z1416 12) 28)⟩,⟨(R u80 Z2471 80),Z5974,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3434,(R Z6820 u88 88),Z3434,Z3434⟩⟩,⟨⟨(R Z562 u76 76),(R Z4719 u56 56),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1606,Z5512,Z1606,Z1606⟩,⟨(R u124 (R u116 Z2663 116) 124),Z6142,(R u124 (R u116 Z2663 116) 124),(R u124 (R u116 Z2663 116) 124)⟩,⟨Z3761,Z7054,Z3761,Z3761⟩⟩,⟨⟨Z929,Z5147,Z929,Z929⟩,⟨(R u116 Z1864 116),(R (R Z5628 u56 56) u103 103),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u116 Z2871 116),(R Z6404 u88 88),(R u116 Z2871 116),(R u116 Z2871 116)⟩,⟨Z4172,(R Z7265 u104 104),Z4172,Z4172⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4406 u56 56),(R Z7576 u88 88),(R u65 Z118 65)⟩,⟨Z1203,Z5298,Z1203,Z1203⟩,⟨Z2244,Z5769,Z2244,Z2244⟩,⟨Z3260,Z6676,Z3260,Z3260⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4588,Z7777,(R u80 (R u72 Z384 72) 80)⟩,⟨(R u93 Z1490 93),Z5406,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2511 113),Z6014,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3500,(R (R Z6862 u64 64) u104 104),Z3500,Z3500⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5083,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1736,Z5540,Z1736,Z1736⟩,⟨Z2731,(R Z6204 u104 104),Z2731,Z2731⟩,⟨Z3847,(R Z7099 u104 104),Z3847,Z3847⟩⟩,⟨⟨Z970,Z5172,Z970,Z970⟩,⟨(R Z1975 u110 110),Z5653,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2978,(R Z6448 u64 64),Z2978,Z2978⟩,⟨Z4211,(R Z7320 u88 88),Z4211,Z4211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4276,Z7390,(R u65 Z24 65)⟩,⟨(R u28 Z1003 28),Z5202,(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨(R u109 Z2122 109),(R (R Z5683 u56 56) u103 103),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z3030 124),Z6536,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u1 Z206 1),Z4467,(R Z7645 u88 88),(R u1 Z206 1)⟩,⟨Z1341,Z5335,Z1341,Z1341⟩,⟨(R u109 Z2320 109),(R Z5817 u103 103),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u124 Z3309 124),Z6755,(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨Z495,(R (R Z4634 u56 56) u103 103),(R Z7831 u64 64),Z495⟩,⟨(R u93 Z1530 93),Z5443,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u116 (R u113 Z2552 113) 116),Z6066,(R u116 (R u113 Z2552 113) 116),(R u116 (R u113 Z2552 113) 116)⟩,⟨Z3615,Z6950,Z3615,Z3615⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z5109,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨Z1799,Z5580,Z1799,Z1799⟩,⟨Z2780,Z6260,Z2780,Z2780⟩,⟨Z4130,Z7178,Z4130,Z4130⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4318,(R Z7510 u88 88),(R u1 Z41 1)⟩,⟨Z1107,Z5242,Z1107,Z1107⟩,⟨Z2182,Z5723,Z2182,Z2182⟩,⟨(R u124 Z3081 124),Z6574,(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨Z281,Z4515,(R (R Z7684 u64 64) u88 88),Z281⟩,⟨Z1380,Z5358,Z1380,Z1380⟩,⟨(R u46 (R u45 Z2338 45) 46),(R Z5858 u56 56),(R u46 (R u45 Z2338 45) 46),(R u46 (R u45 Z2338 45) 46)⟩,⟨Z3357,Z6799,Z3357,Z3357⟩⟩,⟨⟨Z524,Z4687,Z524,Z524⟩,⟨(R u29 Z1568 29),Z5480,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u116 (R u113 Z2604 113) 116),Z6114,(R u116 (R u113 Z2604 113) 116),(R u116 (R u113 Z2604 113) 116)⟩,⟨Z3680,Z7002,Z3680,Z3680⟩⟩,⟨⟨Z894,Z5129,Z894,Z894⟩,⟨Z1831,(R Z5609 u103 103),Z1831,Z1831⟩,⟨Z2820,Z6368,Z2820,Z2820⟩,⟨Z4155,(R Z7229 u88 88),Z4155,Z4155⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4370,(R Z7544 u104 104),(R u1 Z90 1)⟩,⟨Z1158,Z5267,Z1158,Z1158⟩,⟨Z2223,Z5745,Z2223,Z2223⟩,⟨(R Z3205 u110 110),(R Z6616 u104 104),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R Z321 u8 8),Z4555,Z7750,(R Z321 u8 8)⟩,⟨(R u28 Z1424 28),(R Z5382 u103 103),(R u28 Z1424 28),(R u28 Z1424 28)⟩,⟨(R u49 Z2491 49),(R Z5982 u88 88),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3462,Z6839,Z3462,Z3462⟩⟩,⟨⟨(R u28 (R u12 Z568 12) 28),Z5063,(R u28 (R u12 Z568 12) 28),(R u28 (R u12 Z568 12) 28)⟩,⟨(R u80 Z1648 80),Z5519,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u124 (R u116 Z2669 116) 124),Z6164,(R u124 (R u116 Z2669 116) 124),(R u124 (R u116 Z2669 116) 124)⟩,⟨Z3765,Z7064,Z3765,Z3765⟩⟩,⟨⟨Z933,Z5156,Z933,Z933⟩,⟨(R Z1920 u103 103),(R Z5634 u56 56),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u49 Z2895 49),Z6416,(R u49 Z2895 49),(R u49 Z2895 49)⟩,⟨Z4182,(R (R Z7271 u64 64) u104 104),Z4182,Z4182⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4426,Z7590,(R u65 Z128 65)⟩,⟨(R (R Z1226 u8 8) u56 56),(R Z5309 u56 56),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨Z2253,(R Z5784 u56 56),Z2253,Z2253⟩,⟨Z3292,Z6684,Z3292,Z3292⟩⟩,⟨⟨(R u1 Z408 1),Z4595,(R Z7790 u64 64),(R u1 Z408 1)⟩,⟨(R u93 Z1494 93),Z5411,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2515 113),Z6022,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3506,(R Z6868 u64 64),Z3506,Z3506⟩⟩,⟨⟨(R u80 Z708 80),Z5091,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1751,(R Z5551 u103 103),Z1751,Z1751⟩,⟨(R Z2756 u56 56),Z6216,(R Z2756 u56 56),(R Z2756 u56 56)⟩,⟨Z3855,(R Z7111 u88 88),Z3855,Z3855⟩⟩,⟨⟨Z980,Z5177,Z980,Z980⟩,⟨Z1987,Z5657,Z1987,Z1987⟩,⟨(R u124 Z2985 124),(R Z6460 u88 88),(R u124 Z2985 124),(R u124 Z2985 124)⟩,⟨Z4227,Z7328,Z4227,Z4227⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4239 u56 56),Z7353,(R u1 Z4 1)⟩,⟨Z986,Z5186,Z986,Z986⟩,⟨Z2032,Z5666,Z2032,Z2032⟩,⟨Z2990,(R Z6474 u88 88),Z2990,Z2990⟩⟩,⟨⟨(R u12 Z150 12),Z4447,(R Z7604 u64 64),(R u12 Z150 12)⟩,⟨(R u93 Z1286 93),Z5317,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2270,Z5796,Z2270,Z2270⟩,⟨(R u124 Z3297 124),Z6696,(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4607 u56 56),(R Z7800 u104 104),(R u65 Z447 65)⟩,⟨(R u93 Z1499 93),(R Z5423 u103 103),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2520 113),Z6034,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3545,Z6901,Z3545,Z3545⟩⟩,⟨⟨(R (R (R Z747 u13 13) u16 16) u47 47),Z5096,(R (R (R Z747 u13 13) u16 16) u47 47),(R (R (R Z747 u13 13) u16 16) u47 47)⟩,⟨Z1759,(R Z5559 u103 103),Z1759,Z1759⟩,⟨Z2769,Z6228,Z2769,Z2769⟩,⟨Z3873,(R Z7137 u104 104),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4288,(R Z7493 u104 104),(R u65 Z29 65)⟩,⟨(R u116 Z1031 116),Z5213,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z2150,(R Z5698 u56 56),Z2150,Z2150⟩,⟨(R u124 Z3035 124),Z6550,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z247,Z4479,(R Z7655 u88 88),Z247⟩,⟨(R Z1355 u92 92),Z5342,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u109 Z2325 109),(R (R Z5828 u56 56) u103 103),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3320,Z6766,Z3320,Z3320⟩⟩,⟨⟨(R Z506 u76 76),Z4651,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u93 Z1535 93),(R Z5460 u56 56),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2557 113),Z6084,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3633,(R Z6958 u64 64),Z3633,Z3633⟩⟩,⟨⟨(R u80 Z819 80),Z5117,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R Z1814 u103 103),(R Z5590 u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2785,Z6274,Z2785,Z2785⟩,⟨Z4139,Z7202,Z4139,Z4139⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4330,Z7529,(R u65 Z63 65)⟩,⟨Z1120,Z5249,Z1120,Z1120⟩,⟨(R Z2188 u110 110),(R (R Z5728 u56 56) u103 103),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u124 (R u116 Z3092 116) 124),Z6588,(R u124 (R u116 Z3092 116) 124),(R u124 (R u116 Z3092 116) 124)⟩⟩,⟨⟨(R u72 Z287 72),Z4527,Z7737,(R u72 Z287 72)⟩,⟨(R Z1408 u92 92),Z5368,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2420 109),Z5868,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3378,Z6808,Z3378,Z3378⟩⟩,⟨⟨Z555,Z4703,Z555,Z555⟩,⟨(R u93 Z1583 93),Z5492,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2615 113),(R Z6124 u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3696,(R (R Z7015 u64 64) u104 104),Z3696,Z3696⟩⟩,⟨⟨Z908,Z5139,Z908,Z908⟩,⟨(R u116 Z1847 116),Z5618,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2835,Z6386,Z2835,Z2835⟩,⟨Z4163,Z7248,Z4163,Z4163⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4386,(R Z7551 u64 64),(R u1 Z101 1)⟩,⟨Z1193,(R Z5281 u56 56),Z1193,Z1193⟩,⟨Z2236,(R Z5753 u103 103),Z2236,Z2236⟩,⟨Z3211,Z6634,Z3211,Z3211⟩⟩,⟨⟨(R u72 Z329 72),Z4568,(R Z7762 u64 64),(R u72 Z329 72)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R Z5391 u103 103),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u49 Z2497 49),Z5996,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3488,(R Z6848 u104 104),Z3488,Z3488⟩⟩,⟨⟨(R u28 (R u12 Z579 12) 28),Z5075,(R u28 (R u12 Z579 12) 28),(R u28 (R u12 Z579 12) 28)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5527,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u116 Z2677 116),Z6180,(R u116 Z2677 116),(R u116 Z2677 116)⟩,⟨Z3818,Z7086,Z3818,Z3818⟩⟩,⟨⟨Z958,(R Z5161 u56 56),Z958,Z958⟩,⟨Z1943,Z5641,Z1943,Z1943⟩,⟨Z2946,Z6430,Z2946,Z2946⟩,⟨Z4188,(R Z7308 u88 88),Z4188,Z4188⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4256,(R Z7362 u104 104),(R u1 Z13 1)⟩,⟨(R u28 Z991 28),Z5193,(R u28 Z991 28),(R u28 Z991 28)⟩,⟨(R (R Z2053 u8 8) u56 56),(R Z5672 u103 103),(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨Z3018,(R Z6482 u88 88),Z3018,Z3018⟩⟩,⟨⟨(R u72 Z173 72),(R Z4454 u56 56),Z7614,(R u72 Z173 72)⟩,⟨(R u93 Z1299 93),Z5322,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2279,Z5801,Z2279,Z2279⟩,⟨(R u124 Z3302 124),(R Z6712 u64 64),(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩,⟨⟨Z466,Z4616,(R (R Z7811 u64 64) u104 104),Z466⟩,⟨(R u29 Z1505 29),Z5433,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2529 49),Z6048,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3555,(R Z6916 u64 64),Z3555,Z3555⟩⟩,⟨⟨(R u80 Z756 80),Z5101,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨Z1763,(R Z5568 u56 56),Z1763,Z1763⟩,⟨Z2773,Z6242,Z2773,Z2773⟩,⟨Z3882,(R Z7148 u104 104),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4296,(R Z7500 u64 64),(R u65 Z34 65)⟩,⟨(R u93 Z1076 93),Z5226,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z2160 u41 41),(R Z5713 u56 56),(R Z2160 u41 41),(R Z2160 u41 41)⟩,⟨Z3042,Z6560,Z3042,Z3042⟩⟩,⟨⟨(R Z268 u8 8),Z4496,(R (R Z7663 u88 88) u104 104),(R Z268 u8 8)⟩,⟨(R Z1359 u92 92),Z5347,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u46 (R u45 Z2331 45) 46),Z5841,(R u46 (R u45 Z2331 45) 46),(R u46 (R u45 Z2331 45) 46)⟩,⟨Z3328,(R Z6771 u104 104),Z3328,Z3328⟩⟩,⟨⟨(R Z511 u76 76),(R Z4660 u56 56),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u29 Z1555 29),Z5466,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2587 49),Z6092,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3641,(R Z6979 u88 88),Z3641,Z3641⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5121,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1819,Z5596,Z1819,Z1819⟩,⟨Z2807,(R Z6292 u64 64),Z2807,Z2807⟩,⟨Z4146,(R Z7207 u104 104),Z4146,Z4146⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4340 u103 103),Z7534,(R u65 Z67 65)⟩,⟨(R Z1143 u88 88),(R Z5254 u56 56),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2199,(R Z5734 u56 56),Z2199,Z2199⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6598 u64 64),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z291,(R Z4538 u56 56),(R Z7741 u104 104),Z291⟩,⟨Z1412,(R Z5374 u103 103),Z1412,Z1412⟩,⟨Z2435,Z5962,Z2435,Z2435⟩,⟨Z3385,Z6815,Z3385,Z3385⟩⟩,⟨⟨(R Z559 u76 76),(R Z4715 u56 56),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1593 93),(R Z5499 u56 56),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u116 Z2660 116),Z6136,(R u116 Z2660 116),(R u116 Z2660 116)⟩,⟨Z3724,Z7039,Z3724,Z3724⟩⟩,⟨⟨Z924,Z5143,Z924,Z924⟩,⟨(R u116 Z1858 116),Z5623,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R Z2839 u103 103),(R Z6398 u64 64),(R Z2839 u103 103),(R Z2839 u103 103)⟩,⟨Z4168,(R Z7257 u104 104),Z4168,Z4168⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4395,(R (R Z7570 u88 88) u104 104),(R u65 Z115 65)⟩,⟨(R Z1198 u88 88),Z5293,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2240,(R Z5763 u103 103),Z2240,Z2240⟩,⟨Z3242,Z6644,Z3242,Z3242⟩⟩,⟨⟨(R Z352 u103 103),Z4583,(R Z7773 u104 104),(R Z352 u103 103)⟩,⟨(R u93 Z1487 93),Z5401,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2507 113),Z6004,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3495,(R Z6856 u104 104),Z3495,Z3495⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z5079,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨Z1723,Z5536,Z1723,Z1723⟩,⟨(R u113 Z2714 113),Z6194,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3825,Z7092,Z3825,Z3825⟩⟩,⟨⟨Z967,(R Z5167 u103 103),Z967,Z967⟩,⟨(R (R Z1971 u104 104) u110 110),(R Z5648 u56 56),(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R u124 Z2973 124),Z6438,(R u124 Z2973 124),(R u124 Z2973 124)⟩,⟨Z4203,Z7313,Z4203,Z4203⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4266,(R (R Z7376 u64 64) u104 104),(R u65 Z21 65)⟩,⟨(R u28 Z997 28),Z5197,(R u28 Z997 28),(R u28 Z997 28)⟩,⟨(R u109 Z2115 109),(R Z5676 u56 56),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z3026 124),(R (R Z6490 u64 64) u88 88),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u72 Z186 72),Z4463,(R Z7629 u64 64),(R u72 Z186 72)⟩,⟨(R u28 Z1322 28),Z5331,(R u28 Z1322 28),(R u28 Z1322 28)⟩,⟨(R Z2290 u76 76),(R Z5812 u56 56),(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z3306,Z6750,Z3306,Z3306⟩⟩,⟨⟨Z478,(R Z4623 u103 103),Z7825,Z478⟩,⟨(R u93 Z1527 93),(R Z5439 u56 56),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u116 (R u113 Z2549 113) 116),(R Z6056 u88 88),(R u116 (R u113 Z2549 113) 116),(R u116 (R u113 Z2549 113) 116)⟩,⟨Z3591,Z6946,Z3591,Z3591⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z5106,(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨Z1788,Z5575,Z1788,Z1788⟩,⟨Z2777,Z6254,Z2777,Z2777⟩,⟨Z4123,(R Z7169 u64 64),Z4123,Z4123⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4310,(R Z7505 u88 88),(R u1 Z38 1)⟩,⟨(R u93 Z1088 93),Z5235,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z2176,Z5719,Z2176,Z2176⟩,⟨Z3051,(R Z6568 u64 64),Z3051,Z3051⟩⟩,⟨⟨(R u72 Z275 72),Z4508,(R (R Z7672 u64 64) u88 88),(R u72 Z275 72)⟩,⟨(R u28 Z1369 28),Z5353,(R u28 Z1369 28),(R u28 Z1369 28)⟩,⟨(R u46 (R u45 Z2335 45) 46),(R Z5849 u56 56),(R u46 (R u45 Z2335 45) 46),(R u46 (R u45 Z2335 45) 46)⟩,⟨Z3351,(R Z6794 u88 88),Z3351,Z3351⟩⟩,⟨⟨(R u12 Z518 12),Z4675,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u29 Z1565 29),Z5474,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2591 49),Z6102,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3649,Z6994,Z3649,Z3649⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5126,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1825,Z5603,Z1825,Z1825⟩,⟨Z2815,Z6362,Z2815,Z2815⟩,⟨Z4151,Z7217,Z4151,Z4151⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4351,(R Z7538 u64 64),(R u65 Z71 65)⟩,⟨Z1148,Z5263,Z1148,Z1148⟩,⟨(R Z2214 u47 47),Z5741,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R (R Z3180 u61 61) u64 64),(R Z6610 u104 104),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨Z300,Z4547,(R Z7746 u104 104),Z300⟩,⟨(R u28 Z1418 28),(R Z5378 u56 56),(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨(R u80 Z2480 80),Z5976,(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3451,(R (R Z6821 u88 88) u104 104),Z3451,Z3451⟩⟩,⟨⟨(R Z563 u76 76),Z4731,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u28 Z1611 28),(R Z5513 u103 103),(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨(R u124 (R u116 Z2665 116) 124),Z6150,(R u124 (R u116 Z2665 116) 124),(R u124 (R u116 Z2665 116) 124)⟩,⟨Z3762,Z7055,Z3762,Z3762⟩⟩,⟨⟨Z930,(R Z5149 u103 103),Z930,Z930⟩,⟨(R Z1866 u104 104),(R Z5630 u103 103),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u116 Z2877 116),Z6410,(R u116 Z2877 116),(R u116 Z2877 116)⟩,⟨(R Z4174 u56 56),(R Z7267 u104 104),(R Z4174 u56 56),(R Z4174 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4414,(R (R Z7577 u64 64) u88 88),(R u65 Z125 65)⟩,⟨Z1206,Z5301,Z1206,Z1206⟩,⟨(R u12 Z2246 12),(R Z5770 u56 56),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3261,Z6678,Z3261,Z3261⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R Z4590 u103 103),Z7778,(R u80 (R u72 Z390 72) 80)⟩,⟨(R u93 Z1491 93),Z5407,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2512 113),Z6016,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3501,Z6864,Z3501,Z3501⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5084 u56 56),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1737,Z5542,Z1737,Z1737⟩,⟨Z2734,Z6206,Z2734,Z2734⟩,⟨Z3848,Z7100,Z3848,Z3848⟩⟩,⟨⟨Z971,Z5173,Z971,Z971⟩,⟨(R (R Z1976 u104 104) u110 110),Z5654,(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨Z2979,(R Z6454 u88 88),Z2979,Z2979⟩,⟨Z4214,Z7322,Z4214,Z4214⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4278,(R Z7394 u64 64),(R u65 Z25 65)⟩,⟨(R u28 Z1006 28),Z5203,(R u28 Z1006 28),(R u28 Z1006 28)⟩,⟨(R u109 Z2128 109),Z5687,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u124 Z3031 124),(R Z6538 u104 104),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R u65 Z221 65),Z4470,(R Z7647 u88 88),(R u65 Z221 65)⟩,⟨Z1350,Z5338,Z1350,Z1350⟩,⟨(R u109 Z2321 109),(R (R Z5819 u56 56) u103 103),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3314,(R Z6756 u104 104),Z3314,Z3314⟩⟩,⟨⟨Z502,(R (R Z4635 u56 56) u103 103),Z7844,Z502⟩,⟨(R u93 Z1531 93),Z5445,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2553 113),(R Z6070 u104 104),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3617,(R Z6951 u104 104),Z3617,Z3617⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z5110,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨Z1800,(R Z5582 u56 56),Z1800,Z1800⟩,⟨Z2781,(R Z6262 u104 104),Z2781,Z2781⟩,⟨Z4132,(R Z7180 u104 104),Z4132,Z4132⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4319,(R (R Z7511 u64 64) u88 88),(R u1 Z42 1)⟩,⟨Z1108,(R Z5243 u56 56),Z1108,Z1108⟩,⟨(R Z2183 u110 110),Z5724,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u124 (R u116 Z3083 116) 124),Z6576,(R u124 (R u116 Z3083 116) 124),(R u124 (R u116 Z3083 116) 124)⟩⟩,⟨⟨Z282,Z4516,(R (R Z7687 u64 64) u88 88),Z282⟩,⟨Z1400,(R Z5359 u56 56),Z1400,Z1400⟩,⟨(R u46 (R u45 Z2339 45) 46),(R Z5859 u56 56),(R u46 (R u45 Z2339 45) 46),(R u46 (R u45 Z2339 45) 46)⟩,⟨Z3359,Z6801,Z3359,Z3359⟩⟩,⟨⟨Z531,Z4691,Z531,Z531⟩,⟨(R u29 Z1569 29),(R Z5482 u103 103),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u116 (R u113 Z2605 113) 116),Z6116,(R u116 (R u113 Z2605 113) 116),(R u116 (R u113 Z2605 113) 116)⟩,⟨Z3684,Z7004,Z3684,Z3684⟩⟩,⟨⟨Z904,Z5133,Z904,Z904⟩,⟨Z1833,Z5610,Z1833,Z1833⟩,⟨Z2822,Z6374,Z2822,Z2822⟩,⟨Z4156,(R Z7231 u88 88),Z4156,Z4156⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4374,(R (R Z7545 u64 64) u104 104),(R u1 Z91 1)⟩,⟨Z1167,(R Z5269 u103 103),Z1167,Z1167⟩,⟨Z2224,Z5746,Z2224,Z2224⟩,⟨Z3206,(R Z6618 u104 104),Z3206,Z3206⟩⟩,⟨⟨(R Z322 u8 8),Z4556,Z7751,(R Z322 u8 8)⟩,⟨(R u28 (R u12 Z1425 12) 28),Z5383,(R u28 (R u12 Z1425 12) 28),(R u28 (R u12 Z1425 12) 28)⟩,⟨(R u49 Z2492 49),(R Z5984 u88 88),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3463,(R Z6840 u104 104),Z3463,Z3463⟩⟩,⟨⟨(R u12 Z569 12),Z5066,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R (R Z1654 u88 88) u92 92),Z5521,(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u124 (R u116 Z2671 116) 124),(R Z6168 u64 64),(R u124 (R u116 Z2671 116) 124),(R u124 (R u116 Z2671 116) 124)⟩,⟨Z3811,(R Z7067 u64 64),Z3811,Z3811⟩⟩,⟨⟨Z934,(R Z5157 u103 103),Z934,Z934⟩,⟨Z1924,Z5636,Z1924,Z1924⟩,⟨(R u113 Z2921 113),(R Z6418 u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z4183,(R Z7277 u64 64),Z4183,Z4183⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4432,(R Z7596 u64 64),(R u65 Z129 65)⟩,⟨Z1254,Z5312,Z1254,Z1254⟩,⟨(R u12 Z2255 12),(R Z5785 u56 56),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3293,(R Z6686 u64 64),Z3293,Z3293⟩⟩,⟨⟨(R u65 Z434 65),Z4596,(R Z7793 u64 64),(R u65 Z434 65)⟩,⟨(R u93 Z1495 93),(R Z5413 u56 56),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2516 113),Z6024,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3528,Z6876,Z3528,Z3528⟩⟩,⟨⟨(R u80 Z709 80),Z5092,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨Z1753,Z5552,Z1753,Z1753⟩,⟨(R Z2757 u56 56),Z6218,(R Z2757 u56 56),(R Z2757 u56 56)⟩,⟨Z3857,(R (R Z7117 u64 64) u88 88),Z3857,Z3857⟩⟩,⟨⟨Z981,(R Z5179 u56 56),Z981,Z981⟩,⟨Z1996,Z5658,Z1996,Z1996⟩,⟨(R u124 Z2986 124),(R (R Z6462 u88 88) u104 104),(R u124 Z2986 124),(R u124 Z2986 124)⟩,⟨Z4231,(R Z7336 u88 88),Z4231,Z4231⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4240 u56 56),(R Z7354 u104 104),(R u1 Z8 1)⟩,⟨Z988,(R Z5188 u56 56),Z988,Z988⟩,⟨Z2035,Z5667,Z2035,Z2035⟩,⟨Z2991,(R Z6476 u88 88),Z2991,Z2991⟩⟩,⟨⟨(R u12 Z156 12),Z4450,(R Z7605 u104 104),(R u12 Z156 12)⟩,⟨(R u93 Z1287 93),Z5318,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u124 Z2271 124),Z5797,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3298,(R Z6700 u64 64),Z3298,Z3298⟩⟩,⟨⟨Z455,(R Z4608 u56 56),(R Z7801 u104 104),Z455⟩,⟨(R u29 Z1502 29),Z5426,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2521 113),Z6036,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3546,Z6903,Z3546,Z3546⟩⟩,⟨⟨(R (R (R Z748 u13 13) u16 16) u47 47),Z5097,(R (R (R Z748 u13 13) u16 16) u47 47),(R (R (R Z748 u13 13) u16 16) u47 47)⟩,⟨Z1760,(R Z5560 u103 103),Z1760,Z1760⟩,⟨Z2770,(R Z6230 u64 64),Z2770,Z2770⟩,⟨Z3875,Z7138,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4290,Z7494,(R u65 Z30 65)⟩,⟨(R (R Z1036 u88 88) u92 92),Z5217,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z2151,Z5700,Z2151,Z2151⟩,⟨Z3037,Z6552,Z3037,Z3037⟩⟩,⟨⟨Z255,Z4486,(R (R Z7659 u64 64) u88 88),Z255⟩,⟨(R Z1356 u92 92),Z5343,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u109 Z2326 109),(R Z5830 u103 103),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3321,(R Z6767 u88 88),Z3321,Z3321⟩⟩,⟨⟨(R Z507 u76 76),Z4654,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u93 Z1536 93),Z5462,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2558 113),Z6086,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3635,(R Z6973 u88 88),Z3635,Z3635⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z5118,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨Z1815,Z5592,Z1815,Z1815⟩,⟨Z2786,Z6278,Z2786,Z2786⟩,⟨Z4140,(R Z7203 u88 88),Z4140,Z4140⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4334,(R Z7530 u64 64),(R u65 Z64 65)⟩,⟨Z1139,(R Z5250 u103 103),Z1139,Z1139⟩,⟨Z2189,(R Z5730 u103 103),Z2189,Z2189⟩,⟨(R u124 (R u116 Z3095 116) 124),Z6590,(R u124 (R u116 Z3095 116) 124),(R u124 (R u116 Z3095 116) 124)⟩⟩,⟨⟨(R u72 Z288 72),Z4531,Z7738,(R u72 Z288 72)⟩,⟨(R Z1409 u92 92),(R Z5369 u56 56),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2421 109),Z5954,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3380,(R Z6810 u104 104),Z3380,Z3380⟩⟩,⟨⟨Z556,Z4704,Z556,Z556⟩,⟨(R u93 Z1590 93),Z5494,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2616 113),Z6130,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3708,Z7017,Z3708,Z3708⟩⟩,⟨⟨Z920,(R Z5140 u103 103),Z920,Z920⟩,⟨Z1848,Z5619,Z1848,Z1848⟩,⟨(R Z2836 u103 103),Z6388,(R Z2836 u103 103),(R Z2836 u103 103)⟩,⟨Z4164,(R Z7249 u104 104),Z4164,Z4164⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4388,Z7559,(R u1 Z102 1)⟩,⟨(R Z1195 u88 88),Z5283,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2237,Z5754,Z2237,Z2237⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),Z6636,(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u72 Z332 72),(R Z4575 u56 56),(R Z7769 u104 104),(R u72 Z332 72)⟩,⟨(R u93 Z1484 93),(R Z5392 u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2498 49),(R Z5998 u104 104),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3489,Z6849,Z3489,Z3489⟩⟩,⟨⟨(R u12 Z580 12),Z5076,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5528 u56 56),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2681,Z6182,Z2681,Z2681⟩,⟨Z3821,(R Z7087 u104 104),Z3821,Z3821⟩⟩,⟨⟨Z959,Z5163,Z959,Z959⟩,⟨Z1956,(R Z5643 u56 56),Z1956,Z1956⟩,⟨Z2965,Z6432,Z2965,Z2965⟩,⟨Z4190,Z7310,Z4190,Z4190⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4258,Z7363,(R u1 Z18 1)⟩,⟨Z992,Z5194,Z992,Z992⟩,⟨(R (R Z2054 u8 8) u56 56),Z5673,(R (R Z2054 u8 8) u56 56),(R (R Z2054 u8 8) u56 56)⟩,⟨(R Z3022 u60 60),(R Z6484 u88 88),(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨(R u72 Z174 72),(R Z4455 u56 56),Z7616,(R u72 Z174 72)⟩,⟨Z1307,(R Z5323 u56 56),Z1307,Z1307⟩,⟨(R u124 Z2280 124),(R Z5803 u56 56),(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨(R u124 Z3303 124),Z6738,(R u124 Z3303 124),(R u124 Z3303 124)⟩⟩,⟨⟨(R u12 Z471 12),Z4618,(R Z7813 u104 104),(R u12 Z471 12)⟩,⟨(R u29 Z1508 29),Z5434,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2530 49),Z6050,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3581,Z6918,Z3581,Z3581⟩⟩,⟨⟨(R u80 Z757 80),Z5102,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1765,Z5570,Z1765,Z1765⟩,⟨Z2774,Z6244,Z2774,Z2774⟩,⟨Z3885,Z7154,Z3885,Z3885⟩⟩⟩,⟨⟨⟨Z35,(R Z4298 u56 56),(R Z7502 u88 88),Z35⟩,⟨(R u93 Z1077 93),(R Z5227 u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2170,Z5715,Z2170,Z2170⟩,⟨Z3043,Z6562,Z3043,Z3043⟩⟩,⟨⟨(R Z269 u8 8),(R Z4498 u56 56),(R (R (R Z7666 u64 64) u88 88) u104 104),(R Z269 u8 8)⟩,⟨Z1360,(R Z5348 u56 56),Z1360,Z1360⟩,⟨(R u46 (R u45 Z2332 45) 46),(R Z5843 u56 56),(R u46 (R u45 Z2332 45) 46),(R u46 (R u45 Z2332 45) 46)⟩,⟨Z3333,Z6772,Z3333,Z3333⟩⟩,⟨⟨Z512,Z4667,Z512,Z512⟩,⟨(R u29 Z1556 29),Z5467,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2588 49),Z6094,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3642,(R (R Z6981 u64 64) u88 88),Z3642,Z3642⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5122,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1820,Z5599,Z1820,Z1820⟩,⟨(R Z2810 u56 56),Z6350,(R Z2810 u56 56),(R Z2810 u56 56)⟩,⟨Z4147,Z7208,Z4147,Z4147⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4342,Z7535,(R u65 Z68 65)⟩,⟨(R Z1144 u88 88),Z5256,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2209,Z5736,Z2209,Z2209⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6600 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z292,(R Z4539 u56 56),(R Z7743 u104 104),Z292⟩,⟨(R u28 Z1414 28),Z5375,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),Z5964,(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,⟨Z3390,(R Z6817 u64 64),Z3390,Z3390⟩⟩,⟨⟨(R Z560 u76 76),(R Z4716 u56 56),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1594 93),Z5501,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u116 Z2661 116),(R Z6138 u104 104),(R u116 Z2661 116),(R u116 Z2661 116)⟩,⟨Z3756,(R Z7045 u104 104),Z3756,Z3756⟩⟩,⟨⟨Z926,(R Z5144 u56 56),Z926,Z926⟩,⟨Z1859,(R Z5626 u103 103),Z1859,Z1859⟩,⟨(R u116 Z2867 116),(R Z6400 u64 64),(R u116 Z2867 116),(R u116 Z2867 116)⟩,⟨Z4170,Z7258,Z4170,Z4170⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4402,(R Z7571 u88 88),(R u65 Z116 65)⟩,⟨(R Z1199 u88 88),(R Z5294 u56 56),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2241,(R (R Z5764 u56 56) u103 103),Z2241,Z2241⟩,⟨Z3258,(R Z6650 u64 64),Z3258,Z3258⟩⟩,⟨⟨(R u72 Z380 72),Z4584,(R Z7774 u104 104),(R u72 Z380 72)⟩,⟨(R u93 Z1488 93),Z5403,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2509 113),Z6010,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3496,(R Z6858 u104 104),Z3496,Z3496⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5081,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1734,Z5537,Z1734,Z1734⟩,⟨(R u113 Z2719 113),Z6198,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3830,Z7093,Z3830,Z3830⟩⟩,⟨⟨Z968,(R (R Z5168 u56 56) u103 103),Z968,Z968⟩,⟨(R (R Z1972 u104 104) u110 110),(R Z5649 u56 56),(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R u124 Z2975 124),Z6444,(R u124 Z2975 124),(R u124 Z2975 124)⟩,⟨Z4206,Z7318,Z4206,Z4206⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4270,Z7379,(R u65 Z22 65)⟩,⟨(R u28 Z1000 28),Z5198,(R u28 Z1000 28),(R u28 Z1000 28)⟩,⟨(R u109 Z2116 109),Z5678,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z3028 124),(R (R Z6492 u64 64) u88 88),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R Z191 u76 76),Z4464,(R Z7643 u88 88),(R Z191 u76 76)⟩,⟨(R u28 Z1323 28),(R Z5332 u103 103),(R u28 Z1323 28),(R u28 Z1323 28)⟩,⟨(R u109 Z2318 109),(R Z5813 u56 56),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u124 Z3307 124),(R Z6752 u88 88),(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩,⟨⟨Z491,(R Z4624 u103 103),(R Z7826 u64 64),Z491⟩,⟨(R u93 Z1528 93),Z5441,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u116 (R u113 Z2550 113) 116),Z6062,(R u116 (R u113 Z2550 113) 116),(R u116 (R u113 Z2550 113) 116)⟩,⟨Z3613,(R Z6947 u88 88),Z3613,Z3613⟩⟩,⟨⟨(R u80 Z806 80),(R Z5107 u103 103),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1789,(R Z5577 u56 56),Z1789,Z1789⟩,⟨Z2778,Z6256,Z2778,Z2778⟩,⟨Z4126,Z7175,Z4126,Z4126⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4314,(R Z7507 u88 88),(R u1 Z39 1)⟩,⟨Z1091,Z5240,Z1091,Z1091⟩,⟨Z2177,Z5720,Z2177,Z2177⟩,⟨(R u124 Z3079 124),(R Z6570 u104 104),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R u72 Z276 72),Z4510,(R Z7679 u88 88),(R u72 Z276 72)⟩,⟨(R u28 Z1370 28),Z5354,(R u28 Z1370 28),(R u28 Z1370 28)⟩,⟨(R u46 (R u45 Z2336 45) 46),Z5852,(R u46 (R u45 Z2336 45) 46),(R u46 (R u45 Z2336 45) 46)⟩,⟨Z3352,Z6796,Z3352,Z3352⟩⟩,⟨⟨(R u12 Z519 12),(R Z4679 u56 56),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u29 Z1566 29),(R Z5477 u56 56),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u116 (R u113 Z2602 113) 116),Z6106,(R u116 (R u113 Z2602 113) 116),(R u116 (R u113 Z2602 113) 116)⟩,⟨Z3651,(R Z7000 u64 64),Z3651,Z3651⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5127,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1827,(R Z5604 u56 56),Z1827,Z1827⟩,⟨Z2817,Z6364,Z2817,Z2817⟩,⟨Z4152,(R Z7219 u104 104),Z4152,Z4152⟩⟩⟩,⟨⟨⟨Z88,(R Z4354 u56 56),(R Z7539 u104 104),Z88⟩,⟨Z1154,(R Z5264 u56 56),Z1154,Z1154⟩,⟨(R (R Z2215 u41 41) u47 47),Z5742,(R (R Z2215 u41 41) u47 47),(R (R Z2215 u41 41) u47 47)⟩,⟨Z3195,(R Z6612 u104 104),Z3195,Z3195⟩⟩,⟨⟨Z314,Z4548,(R (R Z7747 u64 64) u104 104),Z314⟩,⟨(R u28 (R u12 Z1419 12) 28),Z5380,(R u28 (R u12 Z1419 12) 28),(R u28 (R u12 Z1419 12) 28)⟩,⟨(R (R Z2482 u104 104) u110 110),Z5978,(R (R Z2482 u104 104) u110 110),(R (R Z2482 u104 104) u110 110)⟩,⟨Z3452,(R Z6822 u88 88),Z3452,Z3452⟩⟩,⟨⟨Z564,Z5058,Z564,Z564⟩,⟨(R (R Z1630 u16 16) u64 64),Z5516,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u116 Z2667 116),Z6154,(R u116 Z2667 116),(R u116 Z2667 116)⟩,⟨Z3763,(R Z7056 u88 88),Z3763,Z3763⟩⟩,⟨⟨Z931,Z5150,Z931,Z931⟩,⟨(R u109 Z1905 109),Z5632,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R (R Z2890 u88 88) u104 104),Z6412,(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩,⟨(R Z4175 u56 56),(R Z7268 u104 104),(R Z4175 u56 56),(R Z4175 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4415,Z7588,(R u65 Z126 65)⟩,⟨Z1212,(R Z5303 u56 56),Z1212,Z1212⟩,⟨(R u12 Z2249 12),(R Z5779 u56 56),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3263,Z6680,Z3263,Z3263⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),(R Z4592 u103 103),(R Z7781 u64 64),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨(R u93 Z1492 93),(R Z5408 u56 56),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2513 113),Z6018,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3503,Z6865,Z3503,Z3503⟩⟩,⟨⟨Z671,Z5086,Z671,Z671⟩,⟨Z1749,(R Z5543 u103 103),Z1749,Z1749⟩,⟨Z2742,Z6208,Z2742,Z2742⟩,⟨Z3852,(R Z7106 u64 64),Z3852,Z3852⟩⟩,⟨⟨Z972,(R Z5174 u56 56),Z972,Z972⟩,⟨Z1983,(R Z5655 u103 103),Z1983,Z1983⟩,⟨(R u124 Z2983 124),(R Z6456 u88 88),(R u124 Z2983 124),(R u124 Z2983 124)⟩,⟨Z4216,(R Z7324 u104 104),Z4216,Z4216⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4280,(R Z7489 u88 88),(R u65 Z26 65)⟩,⟨Z1018,Z5208,Z1018,Z1018⟩,⟨Z2133,(R Z5689 u56 56),Z2133,Z2133⟩,⟨(R u124 Z3032 124),(R Z6540 u104 104),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R u65 Z227 65),Z4471,(R (R Z7651 u64 64) u88 88),(R u65 Z227 65)⟩,⟨Z1352,Z5339,Z1352,Z1352⟩,⟨(R u109 Z2322 109),(R Z5821 u103 103),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3317,Z6757,Z3317,Z3317⟩⟩,⟨⟨Z503,(R (R Z4636 u56 56) u103 103),Z7846,Z503⟩,⟨(R u93 Z1532 93),Z5448,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2554 113),(R Z6072 u104 104),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3619,Z6952,Z3619,Z3619⟩⟩,⟨⟨(R u80 Z813 80),(R Z5111 u56 56),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨Z1811,Z5587,Z1811,Z1811⟩,⟨Z2782,(R Z6264 u104 104),Z2782,Z2782⟩,⟨Z4134,Z7181,Z4134,Z4134⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4322,Z7522,(R u1 Z44 1)⟩,⟨Z1111,Z5245,Z1111,Z1111⟩,⟨(R Z2184 u110 110),(R Z5725 u103 103),(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨(R u124 (R u116 Z3086 116) 124),Z6582,(R u124 (R u116 Z3086 116) 124),(R u124 (R u116 Z3086 116) 124)⟩⟩,⟨⟨(R u72 Z284 72),Z4519,(R Z7733 u104 104),(R u72 Z284 72)⟩,⟨Z1405,Z5363,Z1405,Z1405⟩,⟨(R u109 Z2409 109),Z5862,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3372,Z6803,Z3372,Z3372⟩⟩,⟨⟨Z550,(R Z4694 u56 56),Z550,Z550⟩,⟨(R u93 Z1580 93),(R Z5483 u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2612 113),Z6118,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3689,(R Z7008 u64 64),Z3689,Z3689⟩⟩,⟨⟨Z905,(R Z5134 u56 56),Z905,Z905⟩,⟨Z1836,Z5611,Z1836,Z1836⟩,⟨Z2828,Z6376,Z2828,Z2828⟩,⟨(R Z4158 u103 103),(R Z7233 u88 88),(R Z4158 u103 103),(R Z4158 u103 103)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4378,Z7547,(R u1 Z92 1)⟩,⟨Z1172,Z5271,Z1172,Z1172⟩,⟨Z2225,(R Z5748 u56 56),Z2225,Z2225⟩,⟨(R Z3207 u110 110),(R Z6620 u104 104),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R Z323 u8 8),(R Z4560 u103 103),Z7752,(R Z323 u8 8)⟩,⟨(R u28 (R u12 Z1427 12) 28),Z5385,(R u28 (R u12 Z1427 12) 28),(R u28 (R u12 Z1427 12) 28)⟩,⟨(R u49 Z2494 49),Z5990,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3464,Z6841,Z3464,Z3464⟩⟩,⟨⟨(R u28 (R u12 Z573 12) 28),Z5068,(R u28 (R u12 Z573 12) 28),(R u28 (R u12 Z573 12) 28)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5522,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u124 (R u116 Z2672 116) 124),Z6170,(R u124 (R u116 Z2672 116) 124),(R u124 (R u116 Z2672 116) 124)⟩,⟨Z3813,Z7082,Z3813,Z3813⟩⟩,⟨⟨Z936,Z5158,Z936,Z936⟩,⟨Z1936,Z5637,Z1936,Z1936⟩,⟨(R u113 Z2927 113),(R Z6420 u104 104),(R u113 Z2927 113),(R u113 Z2927 113)⟩,⟨Z4184,Z7285,Z4184,Z4184⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4435,(R Z7597 u104 104),(R u65 Z130 65)⟩,⟨(R u29 Z1255 29),Z5313,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u12 Z2257 12),(R Z5789 u103 103),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3294,(R Z6688 u64 64),Z3294,Z3294⟩⟩,⟨⟨(R u65 Z440 65),Z4599,(R Z7795 u64 64),(R u65 Z440 65)⟩,⟨(R u93 Z1496 93),Z5418,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2517 113),(R Z6026 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3531,(R Z6877 u64 64),Z3531,Z3531⟩⟩,⟨⟨(R Z722 u110 110),Z5093,(R Z722 u110 110),(R Z722 u110 110)⟩,⟨Z1755,(R Z5555 u56 56),Z1755,Z1755⟩,⟨Z2762,Z6220,Z2762,Z2762⟩,⟨Z3861,Z7128,Z3861,Z3861⟩⟩,⟨⟨Z982,Z5181,Z982,Z982⟩,⟨(R (R Z1999 u37 37) u47 47),(R Z5659 u56 56),(R (R Z1999 u37 37) u47 47),(R (R Z1999 u37 37) u47 47)⟩,⟨(R u124 Z2987 124),(R (R Z6464 u88 88) u104 104),(R u124 Z2987 124),(R u124 Z2987 124)⟩,⟨Z4234,(R Z7338 u88 88),Z4234,Z4234⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4247,Z7355,(R u1 Z11 1)⟩,⟨Z989,(R Z5189 u56 56),Z989,Z989⟩,⟨Z2041,(R Z5668 u56 56),Z2041,Z2041⟩,⟨Z2992,(R Z6478 u88 88),Z2992,Z2992⟩⟩,⟨⟨(R u12 Z161 12),Z4451,(R Z7608 u104 104),(R u12 Z161 12)⟩,⟨(R u93 Z1292 93),(R Z5319 u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2273,(R Z5798 u56 56),Z2273,Z2273⟩,⟨Z3299,Z6704,Z3299,Z3299⟩⟩,⟨⟨Z459,Z4614,(R (R Z7802 u64 64) u104 104),Z459⟩,⟨(R u29 Z1503 29),(R Z5427 u56 56),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2522,Z6038,Z2522,Z2522⟩,⟨Z3547,Z6907,Z3547,Z3547⟩⟩,⟨⟨(R (R Z750 u13 13) u47 47),(R Z5098 u56 56),(R (R Z750 u13 13) u47 47),(R (R Z750 u13 13) u47 47)⟩,⟨Z1761,(R (R Z5562 u56 56) u103 103),Z1761,Z1761⟩,⟨Z2771,(R Z6232 u64 64),Z2771,Z2771⟩,⟨Z3880,(R Z7144 u64 64),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4292,Z7496,(R u65 Z31 65)⟩,⟨(R u29 Z1044 29),(R Z5218 u56 56),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2152,(R Z5709 u103 103),Z2152,Z2152⟩,⟨Z3038,Z6554,Z3038,Z3038⟩⟩,⟨⟨Z256,Z4490,(R (R Z7660 u88 88) u104 104),Z256⟩,⟨(R Z1357 u92 92),Z5345,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R (R u109 Z2328 109) u110 110),(R (R Z5833 u56 56) u103 103),(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,⟨Z3325,Z6769,Z3325,Z3325⟩⟩,⟨⟨(R Z508 u76 76),Z4655,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1552,Z5464,Z1552,Z1552⟩,⟨Z2575,Z6088,Z2575,Z2575⟩,⟨Z3637,(R (R Z6974 u88 88) u104 104),Z3637,Z3637⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R Z5119 u103 103),(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R Z1817 u103 103),Z5593,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2787,Z6286,Z2787,Z2787⟩,⟨Z4142,Z7205,Z4142,Z4142⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4336,(R Z7531 u104 104),(R u65 Z65 65)⟩,⟨Z1140,Z5252,Z1140,Z1140⟩,⟨Z2197,Z5732,Z2197,Z2197⟩,⟨(R u124 (R Z3101 u92 92) 124),Z6594,(R u124 (R Z3101 u92 92) 124),(R u124 (R Z3101 u92 92) 124)⟩⟩,⟨⟨(R u72 Z289 72),Z4535,Z7739,(R u72 Z289 72)⟩,⟨(R Z1410 u92 92),Z5371,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2424 109),Z5956,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3382,Z6811,Z3382,Z3382⟩⟩,⟨⟨Z557,Z4707,Z557,Z557⟩,⟨(R u93 Z1591 93),(R Z5495 u56 56),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2617 113),Z6132,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3719,(R Z7021 u64 64),Z3719,Z3719⟩⟩,⟨⟨Z921,Z5141,Z921,Z921⟩,⟨(R u116 Z1852 116),Z5620,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R Z2837 u103 103),Z6392,(R Z2837 u103 103),(R Z2837 u103 103)⟩,⟨Z4166,Z7250,Z4166,Z4166⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4390 u103 103),(R Z7560 u64 64),(R u1 Z103 1)⟩,⟨(R Z1196 u88 88),(R Z5286 u103 103),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2238,(R Z5757 u56 56),Z2238,Z2238⟩,⟨(R (R (R Z3235 u47 47) u61 61) u64 64),Z6638,(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u72 Z334 72),(R Z4576 u56 56),(R Z7771 u104 104),(R u72 Z334 72)⟩,⟨(R u93 Z1485 93),Z5398,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2505 49),(R Z6000 u104 104),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3491,Z6853,Z3491,Z3491⟩⟩,⟨⟨(R u28 (R u12 Z581 12) 28),Z5077,(R u28 (R u12 Z581 12) 28),(R u28 (R u12 Z581 12) 28)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5533,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2682 49),Z6184,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3823,Z7088,Z3823,Z3823⟩⟩,⟨⟨Z960,Z5164,Z960,Z960⟩,⟨Z1957,Z5645,Z1957,Z1957⟩,⟨(R Z2967 u60 60),Z6434,(R Z2967 u60 60),(R Z2967 u60 60)⟩,⟨Z4199,Z7311,Z4199,Z4199⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4260,(R Z7369 u64 64),(R u65 Z19 65)⟩,⟨(R u28 Z994 28),Z5195,(R u28 Z994 28),(R u28 Z994 28)⟩,⟨(R (R Z2056 u8 8) u56 56),Z5674,(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨(R Z3023 u60 60),(R Z6486 u88 88),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u72 Z179 72),(R Z4456 u56 56),(R Z7617 u64 64),(R u72 Z179 72)⟩,⟨(R u28 Z1309 28),Z5328,(R u28 Z1309 28),(R u28 Z1309 28)⟩,⟨(R u124 Z2282 124),Z5805,(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨Z3304,Z6741,Z3304,Z3304⟩⟩,⟨⟨(R u12 Z472 12),Z4619,(R (R Z7814 u64 64) u104 104),(R u12 Z472 12)⟩,⟨(R u29 Z1509 29),Z5436,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2531 49),Z6052,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3582,Z6925,Z3582,Z3582⟩⟩,⟨⟨Z768,Z5104,Z768,Z768⟩,⟨Z1770,Z5572,Z1770,Z1770⟩,⟨Z2775,(R Z6246 u88 88),Z2775,Z2775⟩,⟨Z3923,(R Z7157 u64 64),Z3923,Z3923⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4300 u56 56),(R Z7503 u88 88),(R u1 Z36 1)⟩,⟨(R u93 Z1082 93),Z5230,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2171,(R Z5717 u103 103),Z2171,Z2171⟩,⟨Z3044,Z6564,Z3044,Z3044⟩⟩,⟨⟨(R Z270 u8 8),(R Z4500 u56 56),(R Z7668 u88 88),(R Z270 u8 8)⟩,⟨(R u28 Z1363 28),Z5350,(R u28 Z1363 28),(R u28 Z1363 28)⟩,⟨(R u46 (R u45 Z2333 45) 46),Z5845,(R u46 (R u45 Z2333 45) 46),(R u46 (R u45 Z2333 45) 46)⟩,⟨Z3335,(R Z6778 u64 64),Z3335,Z3335⟩⟩,⟨⟨(R u12 Z513 12),Z4668,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u29 Z1557 29),(R Z5469 u56 56),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2589 49),(R Z6098 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3644,Z6992,Z3644,Z3644⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5123 u56 56),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1822,(R Z5600 u103 103),Z1822,Z1822⟩,⟨(R Z2811 u56 56),(R Z6354 u88 88),(R Z2811 u56 56),(R Z2811 u56 56)⟩,⟨Z4148,Z7213,Z4148,Z4148⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4347,Z7536,(R u65 Z69 65)⟩,⟨(R Z1145 u88 88),Z5259,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R (R Z2211 u41 41) u47 47),Z5737,(R (R Z2211 u41 41) u47 47),(R (R Z2211 u41 41) u47 47)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6602 u104 104),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z293,(R Z4540 u56 56),(R Z7744 u104 104),Z293⟩,⟨(R u28 Z1415 28),Z5376,(R u28 Z1415 28),(R u28 Z1415 28)⟩,⟨(R u80 Z2468 80),Z5966,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3432,(R Z6819 u88 88),Z3432,Z3432⟩⟩,⟨⟨(R Z561 u76 76),(R Z4718 u56 56),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1595 93),(R Z5504 u56 56),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u124 (R u116 Z2662 116) 124),(R Z6140 u104 104),(R u124 (R u116 Z2662 116) 124),(R u124 (R u116 Z2662 116) 124)⟩,⟨Z3758,(R Z7052 u64 64),Z3758,Z3758⟩⟩,⟨⟨Z927,Z5146,Z927,Z927⟩,⟨(R u116 Z1860 116),(R Z5627 u103 103),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2868,(R Z6402 u88 88),Z2868,Z2868⟩,⟨Z4171,(R Z7264 u64 64),Z4171,Z4171⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4403,(R Z7575 u88 88),(R u65 Z117 65)⟩,⟨Z1202,Z5296,Z1202,Z1202⟩,⟨Z2242,(R Z5767 u103 103),Z2242,Z2242⟩,⟨Z3259,(R Z6652 u64 64),Z3259,Z3259⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4586,(R (R Z7775 u64 64) u104 104),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u93 Z1489 93),(R Z5404 u56 56),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2510 113),Z6012,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3498,(R Z6860 u104 104),Z3498,Z3498⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5082,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1735,(R Z5538 u56 56),Z1735,Z1735⟩,⟨(R u113 Z2720 113),(R Z6202 u104 104),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3843,(R Z7094 u64 64),Z3843,Z3843⟩⟩,⟨⟨Z969,(R Z5170 u103 103),Z969,Z969⟩,⟨(R (R Z1974 u104 104) u110 110),Z5652,(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R u124 Z2976 124),(R Z6446 u64 64),(R u124 Z2976 124),(R u124 Z2976 124)⟩,⟨Z4207,(R Z7319 u64 64),Z4207,Z4207⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4274,(R Z7382 u64 64),(R u65 Z23 65)⟩,⟨Z1001,Z5199,Z1001,Z1001⟩,⟨(R u109 Z2121 109),(R Z5681 u103 103),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z3029 124),Z6534,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u1 Z195 1),Z4466,(R (R Z7644 u88 88) u104 104),(R u1 Z195 1)⟩,⟨Z1327,Z5334,Z1327,Z1327⟩,⟨(R u109 Z2319 109),Z5816,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u124 Z3308 124),Z6754,(R u124 Z3308 124),(R u124 Z3308 124)⟩⟩,⟨⟨Z492,(R Z4631 u103 103),(R Z7829 u64 64),Z492⟩,⟨(R u93 Z1529 93),Z5442,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u116 (R u113 Z2551 113) 116),Z6064,(R u116 (R u113 Z2551 113) 116),(R u116 (R u113 Z2551 113) 116)⟩,⟨Z3614,Z6949,Z3614,Z3614⟩⟩,⟨⟨(R u80 Z807 80),Z5108,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨Z1791,Z5579,Z1791,Z1791⟩,⟨Z2779,Z6258,Z2779,Z2779⟩,⟨Z4128,(R Z7176 u88 88),Z4128,Z4128⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4316,(R Z7509 u88 88),(R u1 Z40 1)⟩,⟨Z1095,Z5241,Z1095,Z1095⟩,⟨Z2178,(R Z5721 u56 56),Z2178,Z2178⟩,⟨(R u124 (R u116 Z3080 116) 124),(R Z6572 u104 104),(R u124 (R u116 Z3080 116) 124),(R u124 (R u116 Z3080 116) 124)⟩⟩,⟨⟨(R u72 Z277 72),Z4514,(R Z7680 u88 88),(R u72 Z277 72)⟩,⟨Z1375,Z5357,Z1375,Z1375⟩,⟨(R u46 (R u45 Z2337 45) 46),(R Z5853 u56 56),(R u46 (R u45 Z2337 45) 46),(R u46 (R u45 Z2337 45) 46)⟩,⟨Z3353,(R Z6798 u104 104),Z3353,Z3353⟩⟩,⟨⟨(R u12 Z522 12),(R Z4680 u56 56),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u29 Z1567 29),Z5479,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u116 (R u113 Z2603 113) 116),Z6108,(R u116 (R u113 Z2603 113) 116),(R u116 (R u113 Z2603 113) 116)⟩,⟨Z3656,(R Z7001 u104 104),Z3656,Z3656⟩⟩,⟨⟨Z883,Z5128,Z883,Z883⟩,⟨Z1829,Z5606,Z1829,Z1829⟩,⟨Z2818,Z6366,Z2818,Z2818⟩,⟨Z4154,(R Z7228 u88 88),Z4154,Z4154⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4362,(R Z7543 u104 104),(R u1 Z89 1)⟩,⟨Z1155,Z5266,Z1155,Z1155⟩,⟨Z2219,(R Z5743 u56 56),Z2219,Z2219⟩,⟨Z3199,(R Z6614 u104 104),Z3199,Z3199⟩⟩,⟨⟨Z320,Z4551,Z7749,Z320⟩,⟨(R u28 (R u12 Z1421 12) 28),Z5381,(R u28 (R u12 Z1421 12) 28),(R u28 (R u12 Z1421 12) 28)⟩,⟨(R u49 Z2490 49),Z5980,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3460,(R Z6826 u88 88),Z3460,Z3460⟩⟩,⟨⟨(R u12 Z567 12),Z5062,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u80 Z1642 80),(R Z5517 u56 56),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u124 (R u116 Z2668 116) 124),Z6156,(R u124 (R u116 Z2668 116) 124),(R u124 (R u116 Z2668 116) 124)⟩,⟨Z3764,Z7059,Z3764,Z3764⟩⟩,⟨⟨Z932,Z5152,Z932,Z932⟩,⟨(R u109 Z1906 109),Z5633,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2893,Z6414,Z2893,Z2893⟩,⟨(R Z4176 u56 56),(R Z7269 u104 104),(R Z4176 u56 56),(R Z4176 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4422,(R Z7589 u104 104),(R u65 Z127 65)⟩,⟨(R (R Z1224 u8 8) u56 56),Z5305,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u12 Z2251 12),Z5781,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u124 Z3291 124),Z6682,(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨Z406,Z4593,Z7789,Z406⟩,⟨(R u93 Z1493 93),Z5410,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2514 113),Z6020,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3505,Z6866,Z3505,Z3505⟩⟩,⟨⟨(R (R Z692 u13 13) u16 16),Z5089,(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨Z1750,(R Z5547 u56 56),Z1750,Z1750⟩,⟨Z2754,Z6214,Z2754,Z2754⟩,⟨Z3854,(R (R Z7110 u88 88) u104 104),Z3854,Z3854⟩⟩,⟨⟨Z979,Z5176,Z979,Z979⟩,⟨Z1984,Z5656,Z1984,Z1984⟩,⟨(R u124 Z2984 124),(R Z6458 u88 88),(R u124 Z2984 124),(R u124 Z2984 124)⟩,⟨Z4219,Z7325,Z4219,Z4219⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4282 u103 103),Z7491,(R u65 Z27 65)⟩,⟨(R u116 Z1019 116),Z5209,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z2136,Z5691,Z2136,Z2136⟩,⟨(R u124 Z3033 124),Z6542,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u65 Z233 65),Z4474,(R (R Z7652 u88 88) u104 104),(R u65 Z233 65)⟩,⟨Z1353,Z5340,Z1353,Z1353⟩,⟨(R u109 Z2323 109),(R (R Z5824 u56 56) u103 103),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3318,(R Z6763 u64 64),Z3318,Z3318⟩⟩,⟨⟨Z504,(R Z4643 u103 103),(R Z7848 u64 64),Z504⟩,⟨(R u93 Z1533 93),Z5455,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2555 113),Z6074,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3620,Z6956,Z3620,Z3620⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z5113,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨(R Z1812 u103 103),Z5588,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2783,Z6266,Z2783,Z2783⟩,⟨Z4136,Z7183,Z4136,Z4136⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4326,(R Z7523 u104 104),(R u1 Z45 1)⟩,⟨Z1114,Z5247,Z1114,Z1114⟩,⟨(R Z2185 u110 110),(R Z5726 u103 103),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u124 (R u116 Z3089 116) 124),Z6584,(R u124 (R u116 Z3089 116) 124),(R u124 (R u116 Z3089 116) 124)⟩⟩,⟨⟨(R u72 Z285 72),Z4520,Z7734,(R u72 Z285 72)⟩,⟨Z1406,Z5364,Z1406,Z1406⟩,⟨(R u109 Z2411 109),(R Z5864 u56 56),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3373,(R Z6805 u64 64),Z3373,Z3373⟩⟩,⟨⟨Z551,(R Z4695 u56 56),Z551,Z551⟩,⟨(R u93 Z1581 93),(R (R Z5484 u56 56) u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2613 113),Z6120,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3690,(R Z7009 u104 104),Z3690,Z3690⟩⟩,⟨⟨Z906,Z5136,Z906,Z906⟩,⟨Z1840,(R Z5613 u56 56),Z1840,Z1840⟩,⟨Z2831,Z6382,Z2831,Z2831⟩,⟨(R Z4160 u103 103),(R Z7235 u88 88),(R Z4160 u103 103),(R Z4160 u103 103)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4382,Z7548,(R u1 Z99 1)⟩,⟨Z1174,Z5278,Z1174,Z1174⟩,⟨Z2234,(R Z5749 u56 56),Z2234,Z2234⟩,⟨(R Z3208 u110 110),(R (R Z6626 u64 64) u104 104),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨(R Z324 u8 8),Z4563,(R Z7753 u64 64),(R Z324 u8 8)⟩,⟨(R u28 (R u12 Z1430 12) 28),(R Z5386 u56 56),(R u28 (R u12 Z1430 12) 28),(R u28 (R u12 Z1430 12) 28)⟩,⟨(R u49 Z2495 49),Z5992,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3465,Z6845,Z3465,Z3465⟩⟩,⟨⟨(R u12 Z574 12),(R Z5069 u56 56),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5524 u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u116 Z2673 116),Z6172,(R u116 Z2673 116),(R u116 Z2673 116)⟩,⟨Z3816,(R Z7083 u88 88),Z3816,Z3816⟩⟩,⟨⟨Z941,Z5159,Z941,Z941⟩,⟨Z1937,Z5638,Z1937,Z1937⟩,⟨(R u113 Z2933 113),Z6422,(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨Z4186,(R Z7289 u64 64),Z4186,Z4186⟩⟩⟩,⟨⟨⟨Z139,Z4442,Z7598,Z139⟩,⟨Z1278,Z5314,Z1278,Z1278⟩,⟨(R u12 Z2260 12),(R (R Z5792 u56 56) u103 103),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u124 Z3295 124),Z6690,(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨(R u65 Z441 65),Z4603,(R Z7798 u104 104),(R u65 Z441 65)⟩,⟨(R u93 Z1497 93),Z5421,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2518 113),(R Z6028 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3540,(R Z6882 u64 64),Z3540,Z3540⟩⟩,⟨⟨Z724,(R Z5094 u103 103),Z724,Z724⟩,⟨Z1756,Z5557,Z1756,Z1756⟩,⟨Z2763,Z6222,Z2763,Z2763⟩,⟨Z3866,(R Z7129 u104 104),Z3866,Z3866⟩⟩,⟨⟨Z984,(R Z5183 u56 56),Z984,Z984⟩,⟨(R (R Z2003 u37 37) u47 47),Z5661,(R (R Z2003 u37 37) u47 47),(R (R Z2003 u37 37) u47 47)⟩,⟨(R u124 Z2988 124),(R Z6466 u88 88),(R u124 Z2988 124),(R u124 Z2988 124)⟩,⟨Z4235,(R Z7339 u88 88),Z4235,Z4235⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31091 ok31091)
