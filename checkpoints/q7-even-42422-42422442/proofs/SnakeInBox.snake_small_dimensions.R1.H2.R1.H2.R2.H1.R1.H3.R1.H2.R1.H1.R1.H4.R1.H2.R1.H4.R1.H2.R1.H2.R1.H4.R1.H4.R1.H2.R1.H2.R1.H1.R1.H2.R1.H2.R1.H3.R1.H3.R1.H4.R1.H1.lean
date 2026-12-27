import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1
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
private def s38755 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162371) (lf 134149948997646) (lf 57349)) (node (lf 1368227) (lf 878301994170105896) (lf 1368227) (lf 1368227)) (node (lf 1614019) (lf 7822338307344378200092) (lf 1614019) (lf 1614019)) (node (lf 8265118743802991411352) (lf 963882476215320652) (lf 8265118743802991411352) (lf 8265118743802991411352))) (node (node (lf 79791760605869319544422404) (lf 3506487) (lf 90170020102166) (lf 79791760605869319544422404)) (node (lf 128104447385737) (lf 123151745310772) (lf 128104447385737) (lf 128104447385737)) (node (lf 128106595147973) (lf 954849988058923038) (lf 128106595147973) (lf 128106595147973)) (node (lf 141302345490649) (lf 14496784472) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 663567) (lf 3309923) (lf 127557308317776) (lf 663567)) (node (lf 12282388627) (lf 7895909108658213191704) (lf 12282388627) (lf 12282388627)) (node (lf 61029271330887) (lf 864785690750517292) (lf 61029271330887) (lf 61029271330887)) (node (lf 16577847527) (lf 82472499068936) (lf 16577847527) (lf 16577847527))) (node (node (lf 1253401) (lf 756694358065217564) (lf 9002983986652628320312) (lf 1253401)) (node (lf 101717040758936) (lf 7896161310237346398232) (lf 101717040758936) (lf 101717040758936)) (node (lf 1761367) (lf 8265096203806836424750) (lf 1761367) (lf 1761367)) (node (lf 7986913395) (lf 90169349013516) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 1597587) (lf 3293449) (lf 1153029266276384782) (lf 1597587)) (node (lf 1026915284114751620) (lf 900827139401121836) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 125908377247941) (lf 7895963155152276619294) (lf 125908377247941) (lf 125908377247941)) (node (lf 1827027) (lf 1062934733338279944) (lf 1827027) (lf 1827027))) (node (node (lf 80396297311661228071944203) (lf 3342661) (lf 91270471270436) (lf 80396297311661228071944203)) (node (lf 8633859947400709554314) (lf 105558351306816) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8560262142083443769540) (lf 7084333443002902364200) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 106994141370981130044981282) (lf 1062939682415673380) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 29139004465171) (lf 3482023) (lf 135255768875116) (lf 29139004465171)) (node (lf 93694038668630720082395158) (lf 7379454317788934766616) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 6510223437) (lf 864785691690139692) (lf 6510223437) (lf 6510223437)) (node (lf 16040960235) (lf 7969732104954111623176) (lf 16040960235) (lf 16040960235))) (node (node (lf 101715094462613) (lf 900805692213452828) (lf 8781623064364780814404) (lf 101715094462613)) (node (lf 1466539) (lf 6420223628153316507676) (lf 1466539) (lf 1466539)) (node (lf 119311441748119) (lf 954873077803057204) (lf 119311441748119) (lf 119311441748119)) (node (lf 16443654356) (lf 1153011673955860492) (lf 16443654356) (lf 16443654356)))) (node (node (node (lf 10000375941) (lf 3391773) (lf 1153055654555844622) (lf 10000375941)) (node (lf 8486285992611741450374) (lf 878301994572759086) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 98531217821735768159698950) (lf 7527055295275178770462) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 6241755165) (lf 1098963530625744908) (lf 6241755165) (lf 6241755165))) (node (node (lf 95118293049483) (lf 3440975) (lf 130853024677926) (lf 95118293049483)) (node (lf 1062944631225090188) (lf 1008916274136809539) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 42336231399437) (lf 7379517376979811090472) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315726437) (lf 140750642962500) (lf 7315726437) (lf 7315726437))) (node (node (lf 7822122132367603810436) (lf 3506557) (lf 7969876235535350530084) (lf 7822122132367603810436)) (node (lf 7010591510958326464662) (lf 7527055291976643887128) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8929188018558074372242) (lf 8265096202707324796972) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 15906480301) (lf 7305793433487435923464) (lf 15906480301) (lf 15906480301))) (node (node (lf 1286299) (lf 756691603313459230) (lf 1153049061244076102) (lf 1286299)) (node (lf 12684992669) (lf 7895981168451274506268) (lf 12684992669) (lf 12684992669)) (node (lf 1777753) (lf 8265006136212335362102) (lf 1777753) (lf 1777753)) (node (lf 7986913337) (lf 1153029266142167052) (lf 7986913337) (lf 7986913337)))) (node (node (node (lf 4765048839) (lf 3162407) (lf 7305739396888977145876) (lf 4765048839)) (node (lf 7046766629) (lf 105564055535668) (lf 7046766629) (lf 7046766629)) (node (lf 57730333745223) (lf 7822239229252087496734) (lf 57730333745223) (lf 57730333745223)) (node (lf 15101321431) (lf 140747891392526) (lf 15101321431) (lf 15101321431))) (node (node (lf 5301854223) (lf 3391835) (lf 118760409858116) (lf 5301854223)) (node (lf 855780147877691534) (lf 117660831105102) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 114912724033677) (lf 7896125290236420390952) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906676901) (lf 7305541231908302716936) (lf 15906676901) (lf 15906676901))) (node (node (lf 87421443301511) (lf 819738699561877528) (lf 7969876246530466807864) (lf 87421443301511)) (node (lf 35737953542169) (lf 7379562404179991855128) (lf 35737953542169) (lf 35737953542169)) (node (lf 117112149942421) (lf 7379562416274619760686) (lf 117112149942421) (lf 117112149942421)) (node (lf 16040960233) (lf 1153040260990173192) (lf 16040960233) (lf 16040960233))) (node (node (lf 8117414155484147122316) (lf 900806791725080606) (lf 1153052360986968152) (lf 8117414155484147122316)) (node (lf 12819226783) (lf 963856087936040988) (lf 12819226783) (lf 12819226783)) (node (lf 6510288969) (lf 918839882334961728) (lf 6510288969) (lf 6510288969)) (node (lf 208914457788476) (lf 6124994650483552600078) (lf 208914457788476) (lf 208914457788476))))) (node (node (node (node (lf 1138821) (lf 3260675) (lf 7674593210272011567118) (lf 1138821)) (node (lf 29140078370853) (lf 1008898681950724136) (lf 29140078370853) (lf 29140078370853)) (node (lf 1613893) (lf 963856087936253980) (lf 1613893) (lf 1613893)) (node (lf 1008925627771322520) (lf 1008922871206674510) (lf 1008925627771322520) (lf 1008925627771322520))) (node (node (lf 92919001325701) (lf 3473723) (lf 108861718052886) (lf 92919001325701)) (node (lf 1044928033423917192) (lf 107214598160438) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 114912455614601) (lf 8265105202209998159902) (lf 114912455614601) (lf 114912455614601)) (node (lf 141302345474257) (lf 16375513115) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 663561) (lf 3309929) (lf 135253889826896) (lf 663561)) (node (lf 31339638579221) (lf 711652307498156056) (lf 31339638579221) (lf 31339638579221)) (node (lf 100949364581849158054887438) (lf 954857684640104492) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 16577781927) (lf 101164197019656) (lf 16577781927) (lf 16577781927))) (node (node (lf 31337759301641) (lf 783712101566103580) (lf 1153055657374416952) (lf 31337759301641)) (node (lf 499763) (lf 6346391615862070296604) (lf 499763) (lf 499763)) (node (lf 65426915254295) (lf 100060793061428) (lf 65426915254295) (lf 65426915254295)) (node (lf 16577880275) (lf 108861046964236) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 2483101701) (lf 3408145) (lf 9002902898769591320590) (lf 2483101701)) (node (lf 88859811084653856798556166) (lf 94568939372588) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8412670172896167502018) (lf 6715389548831227346974) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1728667) (lf 9395462156) (lf 1728667) (lf 1728667))) (node (node (lf 11476787339) (lf 3342663) (lf 114360215797796) (lf 11476787339)) (node (lf 4094009381) (lf 963875879145463872) (lf 4094009381) (lf 4094009381)) (node (lf 8560262142083443769480) (lf 7822203205952626606120) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1876163) (lf 936839992360697894) (lf 1876163) (lf 1876163))) (node (node (lf 46732801155093) (lf 3408249) (lf 17181818990) (lf 46732801155093)) (node (lf 93696104730989123407757334) (lf 774702702281457688) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 15101206733) (lf 7527172396562072010796) (lf 15101206733) (lf 15101206733)) (node (lf 1071986469458493610) (lf 6789149491433807593480) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 119309428007063) (lf 89620667285532) (lf 9003056050843736145988) (lf 119309428007063)) (node (lf 4362575925) (lf 7527028272577902870556) (lf 4362575925) (lf 4362575925)) (node (lf 119311441649815) (lf 954875276826345524) (lf 119311441649815) (lf 119311441649815)) (node (lf 2023543) (lf 1153012773467504652) (lf 2023543) (lf 2023543)))) (node (node (node (lf 13221666949) (lf 3522845) (lf 101165002326036) (lf 13221666949)) (node (lf 2751782949) (lf 900827139535339566) (lf 2751782949) (lf 2751782949)) (node (lf 963880284776317062) (lf 8264925058224903012382) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15101304989) (lf 698140415144149006) (lf 15101304989) (lf 15101304989))) (node (node (lf 112710479093893) (lf 3391829) (lf 107764488110136) (lf 112710479093893)) (node (lf 3154468903) (lf 954875282128011340) (lf 3154468903) (lf 3154468903)) (node (lf 59928820162573) (lf 7379562412976084877352) (lf 59928820162573) (lf 59928820162573)) (node (lf 7852630117) (lf 1062958374113345606) (lf 7852630117) (lf 7852630117))) (node (node (lf 954848893111279748) (lf 734172511369134104) (lf 1153040262869221412) (lf 954848893111279748)) (node (lf 9076653869361651826838) (lf 819738698689445912) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 48933972254741) (lf 900815587817979950) (lf 48933972254741) (lf 48933972254741)) (node (lf 1648378493627318350) (lf 1153029265873731592) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 1286173) (lf 878296495940796446) (lf 8781623070961850581072) (lf 1286173)) (node (lf 4362592303) (lf 7084333436405832597532) (lf 4362592303) (lf 4362592303)) (node (lf 48934106603545) (lf 7896125297933001785398) (lf 48934106603545) (lf 48934106603545)) (node (lf 7852597337) (lf 7969930265536739541004) (lf 7852597337) (lf 7852597337)))) (node (node (node (lf 13355786375) (lf 3309863) (lf 1153022669609173012) (lf 13355786375)) (node (lf 3825541129) (lf 112155286732835) (lf 3825541129) (lf 3825541129)) (node (lf 57729796874309) (lf 7527136360068471586846) (lf 57729796874309) (lf 57729796874309)) (node (lf 14967038111) (lf 891797948303196180) (lf 14967038111) (lf 14967038111))) (node (node (lf 96217938911367) (lf 3539291) (lf 134153572876356) (lf 96217938911367)) (node (lf 1071961176664227982) (lf 1008922875703066708) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 130305886822541) (lf 1008898681950814248) (lf 130305886822541) (lf 130305886822541)) (node (lf 9003074085041038983332) (lf 78074452492296) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 118207768879239) (lf 900827138058944536) (lf 1153029269094957112) (lf 118207768879239)) (node (lf 3825639449) (lf 7896071238244798824472) (lf 3825639449) (lf 3825639449)) (node (lf 134704738771141) (lf 7896071250339426730030) (lf 134704738771141) (lf 134704738771141)) (node (lf 16040927441) (lf 6051171644292049518604) (lf 16040927441) (lf 16040927441))) (node (node (lf 10551960982613777399830) (lf 89620801503262) (lf 1153055660595642472) (lf 10551960982613777399830)) (node (lf 1441187619047702584) (lf 7379562406379015110684) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 103971162662587912732344344) (lf 963875879145553984) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 17249001663) (lf 8781325797102559870990) (lf 17249001663) (lf 17249001663))))) (node (node (node (node (lf 1138823) (lf 3416479) (lf 7674674275065304383502) (lf 1138823)) (node (lf 95119098552453) (lf 94568939159596) (lf 95119098552453) (lf 95119098552453)) (node (lf 97926090784102505085681668) (lf 8265105201110486532124) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 778323) (lf 698139315229851656) (lf 778323) (lf 778323))) (node (node (lf 756688309476966532) (lf 3440961) (lf 134150485868566) (lf 756688309476966532)) (node (lf 1400875) (lf 1008906378532118582) (lf 1400875) (lf 1400875)) (node (lf 128107132035269) (lf 7084324435803647606824) (lf 128107132035269) (lf 128107132035269)) (node (lf 1153045214564942040) (lf 2097179) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 12013707411) (lf 3309933) (lf 135254426697816) (lf 12013707411)) (node (lf 64324987297813) (lf 711652309242986520) (lf 64324987297813) (lf 64324987297813)) (node (lf 1712209) (lf 7379517379178834346028) (lf 1712209) (lf 1712209)) (node (lf 13282128667113555558440) (lf 118756383326216) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 48929945329673) (lf 107212853116956) (lf 9002902928456405270596) (lf 48929945329673)) (node (lf 11584834534455200006170) (lf 7084261378811794538524) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 65426780905495) (lf 900825483422728244) (lf 65426780905495) (lf 65426780905495)) (node (lf 958579) (lf 129751768203276) (lf 958579) (lf 958579)))) (node (node (node (lf 4630618117) (lf 3162391) (lf 9002947934765865107470) (lf 4630618117)) (node (lf 96218610196615) (lf 963864889196724268) (lf 96218610196615) (lf 96218610196615)) (node (lf 8412670172895966150788) (lf 774706002561171486) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6510321749) (lf 828747552983023628) (lf 6510321749) (lf 6510321749))) (node (node (lf 1946263563) (lf 3539273) (lf 134151425392676) (lf 1946263563)) (node (lf 59926403915789) (lf 918844280247222339) (lf 59926403915789) (lf 59926403915789)) (node (lf 7181295691) (lf 864783491727261736) (lf 7181295691) (lf 7181295691)) (node (lf 1892547) (lf 1062950677531951160) (lf 1892547) (lf 1892547))) (node (node (lf 86321931657363) (lf 3539321) (lf 6789149506826970382372) (lf 86321931657363)) (node (lf 135802505339063) (lf 7527046284777389129752) (lf 135802505339063) (lf 135802505339063)) (node (lf 5839167571) (lf 8265042159511796252716) (lf 5839167571) (lf 5839167571)) (node (lf 7315693645) (lf 1153012773199069192) (lf 7315693645) (lf 7315693645))) (node (node (lf 119309428007049) (lf 954848888547205148) (lf 8560226107782356140102) (lf 119309428007049)) (node (lf 4094074925) (lf 6420241642551826022428) (lf 4094074925) (lf 4094074925)) (node (lf 135804653068487) (lf 117653516173364) (lf 135804653068487) (lf 135804653068487)) (node (lf 16577880279) (lf 8560117989505461846028) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 1543577607) (lf 3473695) (lf 118757188632596) (lf 1543577607)) (node (lf 3825541159) (lf 95668451000366) (lf 3825541159) (lf 3825541159)) (node (lf 1646665) (lf 918821190502875166) (lf 1646665) (lf 1646665)) (node (lf 1008927826794610844) (lf 882790748645785614) (lf 1008927826794610844) (lf 1008927826794610844))) (node (node (lf 918820095354028164) (lf 3359063) (lf 127555697705016) (lf 918820095354028164)) (node (lf 7449468967) (lf 963882483530252364) (lf 7449468967) (lf 7449468967)) (node (lf 100344827939107644646129676) (lf 7896071247040891846696) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7852564517) (lf 1044953871208480856) (lf 7852564517) (lf 7852564517))) (node (node (lf 47830836387863) (lf 711652308504789016) (lf 8560262118987189125158) (lf 47830836387863)) (node (lf 31339772813337) (lf 83568118628376) (lf 31339772813337) (lf 31339772813337)) (node (lf 102762089264516544363790356) (lf 963865983540690990) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1648378493358686254) (lf 1153030365385375752) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 10478164998020038606860) (lf 86864908541982) (lf 9003056057440805912656) (lf 10478164998020038606860)) (node (lf 4228243487) (lf 7895990175650529263644) (lf 4228243487) (lf 4228243487)) (node (lf 5973401673) (lf 1008906378532208694) (lf 5973401673) (lf 5973401673)) (node (lf 1693418338862825528) (lf 8707836057283482812428) (lf 1693418338862825528) (lf 1693418338862825528)))) (node (node (node (lf 11208417415) (lf 3375413) (lf 9002893894868871446548) (lf 11208417415)) (node (lf 101716168335525) (lf 5235040308) (lf 101716168335525) (lf 101716168335525)) (node (lf 57729259970569) (lf 8265006123018195828766) (lf 57729259970569) (lf 57729259970569)) (node (lf 53332555800657) (lf 738675561106538518) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 95668115988618) (lf 3440993) (lf 118760544075846) (lf 95668115988618)) (node (lf 385065) (lf 1008923977362178134) (lf 385065) (lf 385065)) (node (lf 8707800064226900869260) (lf 6715398563727063498796) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7986864231) (lf 7969633025762309292040) (lf 7986864231) (lf 7986864231))) (node (node (lf 100615985488007) (lf 107212584894488) (lf 9002902921859335503928) (lf 100615985488007)) (node (lf 3825541145) (lf 7896107267041817853976) (lf 3825541145) (lf 3825541145)) (node (lf 121510330671253) (lf 8265042160611307880494) (lf 121510330671253) (lf 121510330671253)) (node (lf 17248919761) (lf 7969633027961332547596) (lf 17248919761) (lf 17248919761))) (node (node (lf 999886538786652302) (lf 954849988058832926) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1153027620231151800) (lf 7896071240443822080028) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 123709622509769) (lf 8265105220901695832128) (lf 123709622509769) (lf 123709622509769)) (node (lf 140753999085758) (lf 101164599672846) (lf 140753999085758) (lf 140753999085758))))) (node (node (node (node (lf 1204363) (lf 3547567) (lf 7305793436785970806798) (lf 1204363)) (node (lf 774711505958748292) (lf 864785690951942188) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 117111747322053) (lf 7084306415907579953182) (lf 117111747322053) (lf 117111747322053)) (node (lf 1827037) (lf 891797947497889800) (lf 1827037) (lf 1827037))) (node (node (lf 900812294652502150) (lf 3178821) (lf 1153022669743390742) (lf 900812294652502150)) (node (lf 15772000427) (lf 918839888039215168) (lf 15772000427) (lf 15772000427)) (node (lf 128106595131529) (lf 7895981175048344272936) (lf 128106595131529) (lf 128106595131529)) (node (lf 827459) (lf 882795697320525860) (lf 827459) (lf 827459))) (node (node (lf 14161436819) (lf 3244399) (lf 134155988795496) (lf 14161436819)) (node (lf 31339772698647) (lf 6420223625954293252120) (lf 31339772698647) (lf 31339772698647)) (node (lf 53331750412361) (lf 7896026213243641315372) (lf 53331750412361) (lf 53331750412361)) (node (lf 15638241449) (lf 135249057988616) (lf 15638241449) (lf 15638241449))) (node (node (lf 10330573028832560988180) (lf 864780749122306076) (lf 9002947964452679057476) (lf 10330573028832560988180)) (node (lf 1548443) (lf 7822131141761518780444) (lf 1548443) (lf 1548443)) (node (lf 103367511405016791359471638) (lf 963875879145439284) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 7852433461) (lf 6789140486433576091660) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 9463472261) (lf 3424537) (lf 8781623034677966864398) (lf 9463472261)) (node (lf 100617059360903) (lf 1008913530458210348) (lf 100617059360903) (lf 100617059360903)) (node (lf 56630687948871) (lf 783713200071098398) (lf 56630687948871) (lf 56630687948871)) (node (lf 6241820749) (lf 972862741059141644) (lf 6241820749) (lf 6241820749))) (node (node (lf 5167620109) (lf 3457357) (lf 107763280150566) (lf 5167620109)) (node (lf 130304812884133) (lf 954873077803057219) (lf 130304812884133) (lf 130304812884133)) (node (lf 15772246155) (lf 954855485616848936) (lf 15772246155) (lf 15772246155)) (node (lf 1990851) (lf 936856485035114564) (lf 1990851) (lf 1990851))) (node (node (lf 117108525703317) (lf 3391869) (lf 9002758795676143108132) (lf 117108525703317)) (node (lf 135801968418983) (lf 783709901536215064) (lf 135801968418983) (lf 135801968418983)) (node (lf 14295916691) (lf 8265060173910305767468) (lf 14295916691) (lf 14295916691)) (node (lf 15906726093) (lf 7969822176946659196936) (lf 15906726093) (lf 15906726093))) (node (node (lf 972878684850651272) (lf 963877533110681628) (lf 8707836089169320017990) (lf 972878684850651272)) (node (lf 499757) (lf 7379472334386467536924) (lf 499757) (lf 499757)) (node (lf 9076798002144061571222) (lf 1008923970718318644) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577650871) (lf 7969876222341210996748) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 2617368583) (lf 3227941) (lf 135249863294996) (lf 2617368583)) (node (lf 57728185999399) (lf 1008901980485607470) (lf 57728185999399) (lf 57728185999399)) (node (lf 40136939708425) (lf 1008893184392462366) (lf 40136939708425) (lf 40136939708425)) (node (lf 6510338079) (lf 1044920335231418382) (lf 6510338079) (lf 6510338079))) (node (node (lf 918828892453707908) (lf 3490135) (lf 135252279214136) (lf 918828892453707908)) (node (lf 131403384971431) (lf 116553870327875) (lf 131403384971431) (lf 131403384971431)) (node (lf 112713566560397) (lf 7822320299542938452008) (lf 112713566560397) (lf 112713566560397)) (node (lf 15638241477) (lf 140753327317100) (lf 15638241477) (lf 15638241477))) (node (node (lf 84023517546404981246148614) (lf 878297595049787416) (lf 1153052357631524902) (lf 84023517546404981246148614)) (node (lf 4362543159) (lf 7084369463003828371480) (lf 4362543159) (lf 4362543159)) (node (lf 119311307530437) (lf 7527091332868290822190) (lf 119311307530437) (lf 119311307530437)) (node (lf 16040911023) (lf 8560262102494514708488) (lf 16040911023) (lf 16040911023))) (node (node (lf 846763051944411276) (lf 819741998096760862) (lf 8781695132953935151192) (lf 846763051944411276)) (node (lf 1581247) (lf 900805692213329948) (lf 1581247) (lf 1581247)) (node (lf 53332287332377) (lf 900825483825446976) (lf 53332287332377) (lf 53332287332377)) (node (lf 1693417238545760312) (lf 1153049057351761932) (lf 1693417238545760312) (lf 1693417238545760312)))) (node (node (node (lf 1677795335) (lf 3359031) (lf 8560226080294565445652) (lf 1677795335)) (node (lf 128105521160359) (lf 116561319460916) (lf 128105521160359) (lf 128105521160359)) (node (lf 57730333745161) (lf 8265042151815214858270) (lf 57730333745161) (lf 57730333745161)) (node (lf 1585320401457348688) (lf 13288128539) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 122893) (lf 3539297) (lf 134153707094086) (lf 122893)) (node (lf 532521) (lf 702645108243398680) (lf 532521) (lf 532521)) (node (lf 52232238784583) (lf 7822203208151649861676) (lf 52232238784583) (lf 52232238784583)) (node (lf 16040927463) (lf 81372987424776) (lf 16040927463) (lf 16040927463))) (node (node (lf 7895918115861830975622) (lf 1008889885857701912) (lf 9002947957855609290808) (lf 7895918115861830975622)) (node (lf 106115288604825) (lf 8265060162915189489688) (lf 106115288604825) (lf 106115288604825)) (node (lf 9003002018649834406036) (lf 8265060175009817395246) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 140753462198480) (lf 81373255860236) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 1335331) (lf 774711505823563816) (lf 1335331) (lf 1335331)) (node (lf 565315) (lf 7822320292945868685340) (lf 565315) (lf 565315)) (node (lf 123709622493337) (lf 1008916274136858696) (lf 123709622493337) (lf 123709622493337)) (node (lf 2105569) (lf 118756785979406) (lf 2105569) (lf 2105569)))))) (node (node (node (node (node (lf 286725) (lf 3187075) (lf 135249460641806) (lf 286725)) (node (lf 1400995) (lf 864783498371137576) (lf 1400995) (lf 1400995)) (node (lf 1630403) (lf 7896125283639350624284) (lf 1630403) (lf 1630403)) (node (lf 1008925627905638552) (lf 1008918473160114252) (lf 1008925627905638552) (lf 1008925627905638552))) (node (node (lf 92919001325703) (lf 3522871) (lf 91269531746326) (lf 92919001325703)) (node (lf 128105521160329) (lf 123158389325876) (lf 128105521160329) (lf 128105521160329)) (node (lf 110514274869385) (lf 963857187447881758) (lf 110514274869385) (lf 110514274869385)) (node (lf 141302345490641) (lf 15570526312) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 106505) (lf 3178857) (lf 129756331606096) (lf 106505)) (node (lf 16308953267) (lf 8264843990133075312664) (lf 16308953267) (lf 16308953267)) (node (lf 61028197523471) (lf 900814488306352172) (lf 61028197523471) (lf 61028197523471)) (node (lf 16040911047) (lf 1153003977105915912) (lf 16040911047) (lf 16040911047))) (node (node (lf 13745439023113) (lf 774708756574732316) (lf 9076770962947600744504) (lf 13745439023113)) (node (lf 864792845495894168) (lf 8265096191712208519192) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 48934106587207) (lf 8265105211006091182126) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577896691) (lf 91268860657676) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 7158066364012550996100) (lf 3326217) (lf 7674737325460087685134) (lf 7158066364012550996100)) (node (lf 1368103) (lf 918828887084204067) (lf 1368103) (lf 1368103)) (node (lf 117111747289221) (lf 8264898036627138740254) (lf 117111747289221) (lf 117111747289221)) (node (lf 1827019) (lf 698136016963354636) (lf 1827019) (lf 1827019))) (node (node (lf 9597722763) (lf 3162439) (lf 101166076067876) (lf 9597722763)) (node (lf 1417261) (lf 107215269249088) (lf 1417261) (lf 1417261)) (node (lf 7969930299079227113608) (lf 7379481348182792060968) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1892581) (lf 1098968479434702884) (lf 1892581) (lf 1892581))) (node (node (lf 15944596496389) (lf 3252619) (lf 17181802604) (lf 15944596496389)) (node (lf 93696104730989123407855654) (lf 7822176175558769311768) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6510223433) (lf 7822284272944942678060) (lf 6510223433) (lf 6510223433)) (node (lf 15906726091) (lf 8560027915313891016712) (lf 15906726091) (lf 15906726091))) (node (node (lf 119307280507029) (lf 900827138327379996) (lf 9002983993249698086980) (lf 119307280507029)) (node (lf 1400987) (lf 756690502795198492) (lf 1400987) (lf 1400987)) (node (lf 122610110881991) (lf 963880277192015924) (lf 122610110881991) (lf 122610110881991)) (node (lf 134706416615636) (lf 7305658327697637818380) (lf 134706416615636) (lf 134706416615636)))) (node (node (node (lf 11074117765) (lf 3440925) (lf 82473304375316) (lf 11074117765)) (node (lf 8486322021408760414342) (lf 864786796906020910) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 127008023060679) (lf 783713201815928862) (lf 127008023060679) (lf 127008023060679)) (node (lf 761885) (lf 1107970729880502284) (lf 761885) (lf 761885))) (node (node (lf 112710479093899) (lf 3457359) (lf 134151559610406) (lf 112710479093899)) (node (lf 1062952877763674252) (lf 1008916280780783688) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 59928551710733) (lf 819747496393097256) (lf 59928551710733) (lf 59928551710733)) (node (lf 7852597349) (lf 936857584546742342) (lf 7852597349) (lf 7852597349))) (node (node (lf 954848893111279762) (lf 3539325) (lf 7969885242734605287460) (lf 954848893111279762)) (node (lf 9076653869361651925158) (lf 783709903281045528) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1744981) (lf 8265105209906579554348) (lf 1744981) (lf 1744981)) (node (lf 1067481769849749676) (lf 7674728314962298044424) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1302683) (lf 878294296917508126) (lf 1153055658313941062) (lf 1302683)) (node (lf 105565801250972) (lf 8264916049926136627228) (lf 105565801250972) (lf 105565801250972)) (node (lf 53332287348821) (lf 8265042165009354391606) (lf 53332287348821) (lf 53332287348821)) (node (lf 7986815065) (lf 7969885229540465754124) (lf 7986815065) (lf 7986815065)))) (node (node (node (lf 9597689991) (lf 3211559) (lf 7969822183543728963604) (lf 9597689991)) (node (lf 31338833158153) (lf 105557613084724) (lf 31338833158153) (lf 31338833158153)) (node (lf 48933166964745) (lf 7896026205547059920926) (lf 48933166964745) (lf 48933166964745)) (node (lf 1843423) (lf 9932333076) (lf 1843423) (lf 1843423))) (node (node (lf 5301985295) (lf 3440987) (lf 127556503011396) (lf 5301985295)) (node (lf 1071961176664260774) (lf 123151745400899) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 121510062301325) (lf 8265060171711282511912) (lf 121510062301325) (lf 121510062301325)) (node (lf 16443547845) (lf 7969624018563054534664) (lf 16443547845) (lf 16443547845))) (node (node (lf 100615985504407) (lf 864774695835664408) (lf 8560172056890246201400) (lf 100615985504407)) (node (lf 4362543157) (lf 7527136356769936703512) (lf 4362543157) (lf 4362543157)) (node (lf 121510599237829) (lf 7527136368864564609070) (lf 121510599237829) (lf 121510599237829)) (node (lf 17248936173) (lf 9003056017858387312648) (lf 17248936173) (lf 17248936173))) (node (node (lf 1302559) (lf 900827138461597726) (lf 9076897081329353392216) (lf 1302559)) (node (lf 1564847) (lf 1008892084880834588) (lf 1564847) (lf 1564847)) (node (lf 53332287234073) (lf 7896125303430559924288) (lf 53332287234073) (lf 53332287234073)) (node (lf 1711431637323710524) (lf 7305586271203111387150) (lf 1711431637323710524) (lf 1711431637323710524))))) (node (node (node (node (lf 1204357) (lf 3293443) (lf 7969741115451901263886) (lf 1204357)) (node (lf 88255274414894044227608610) (lf 1008913530189774888) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 46734412161093) (lf 1008892084881047580) (lf 46734412161093) (lf 46734412161093)) (node (lf 778333) (lf 1008923970718318670) (lf 778333) (lf 778333))) (node (node (lf 110511187370117) (lf 3350935) (lf 114359276273686) (lf 110511187370117)) (node (lf 8560118005452542083208) (lf 954863187500105782) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 119310502125705) (lf 6420241649148895789096) (lf 119310502125705) (lf 119310502125705)) (node (lf 141302345441489) (lf 16375832692) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 1225023080049508360) (lf 3342697) (lf 17181573200) (lf 1225023080049508360)) (node (lf 31339638464533) (lf 7084261376612771282968) (lf 31339638464533) (lf 31339638464533)) (node (lf 100949364644900102929465358) (lf 963864884029063212) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15503777959) (lf 107761266884616) (lf 15503777959) (lf 15503777959))) (node (node (lf 48929945346057) (lf 878297595318222876) (lf 7674737355146901635140) (lf 48929945346057)) (node (lf 499739) (lf 6420178592157042720796) (lf 499739) (lf 499739)) (node (lf 65426781003847) (lf 954863182198259764) (lf 65426781003847) (lf 65426781003847)) (node (lf 16577880243) (lf 114358605185036) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 4630585349) (lf 3457297) (lf 1153030365788028942) (lf 4630585349)) (node (lf 88859811120682653817520134) (lf 94563235029036) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7822338331541218279556) (lf 7084324430306089467934) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1663131) (lf 10403020812) (lf 1663131) (lf 1663131))) (node (node (lf 13624270987) (lf 3375433) (lf 118758262374436) (lf 13624270987)) (node (lf 3020201997) (lf 963877535526600768) (lf 3020201997) (lf 3020201997)) (node (lf 8560262142083443753096) (lf 7895990182247599030312) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1876131) (lf 1044926383417786406) (lf 1876131) (lf 1876131))) (node (node (lf 29139004465157) (lf 3424633) (lf 135256305746036) (lf 29139004465157)) (node (lf 101717107957927) (lf 6715389545532692463640) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101206729) (lf 900814488709169196) (lf 15101206729) (lf 15101206729)) (node (lf 1941613) (lf 7969741112153366380552) (lf 1941613) (lf 1941613))) (node (node (lf 101715094446217) (lf 85767142006812) (lf 1153049061109858372) (lf 101715094446217)) (node (lf 4362575917) (lf 756690504540028956) (lf 4362575917) (lf 4362575917)) (node (lf 135804250415255) (lf 963882476215304244) (lf 135804250415255) (lf 135804250415255)) (node (lf 7986798679) (lf 7305739392490930634764) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 13221798021) (lf 3359007) (lf 107762072190996) (lf 13221798021)) (node (lf 31338833174565) (lf 918829992434565166) (lf 31338833174565) (lf 31338833174565)) (node (lf 1035937878814244998) (lf 819741997224329246) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 14832804045) (lf 10403037198) (lf 14832804045) (lf 14832804045))) (node (node (lf 112711552835717) (lf 3424597) (lf 108863999754296) (lf 112711552835717)) (node (lf 3154468879) (lf 954875276826345539) (lf 3154468879) (lf 3154468879)) (node (lf 59928551661581) (lf 7527136365566029725736) (lf 59928551661581) (lf 59928551661581)) (node (lf 7315693637) (lf 1071965573368102982) (lf 7315693637) (lf 7315693637))) (node (node (lf 1237015) (lf 702645109250031640) (lf 1153055656032239652) (lf 1237015)) (node (lf 9076653868811560468630) (lf 864774695634239512) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 64327403610133) (lf 918829986595897390) (lf 64327403610133) (lf 64327403610133)) (node (lf 1648378493627318318) (lf 7674737322161552801800) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 10478020865789331144716) (lf 783715955963707422) (lf 9002983999846767853648) (lf 10478020865789331144716)) (node (lf 4362592287) (lf 7379481341585722294300) (lf 4362592287) (lf 4362592287)) (node (lf 53332287348809) (lf 8265060179407863906358) (lf 53332287348809) (lf 53332287348809)) (node (lf 7852597305) (lf 8707800028486463782924) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 10134610055) (lf 3326247) (lf 7305793440084505690132) (lf 10134610055)) (node (lf 7046897705) (lf 112161125400628) (lf 7046897705) (lf 7046897705)) (node (lf 44535120437257) (lf 864777995108745246) (lf 44535120437257) (lf 44535120437257)) (node (lf 1826975) (lf 936833944576983060) (lf 1826975) (lf 1826975))) (node (node (lf 783713206178758790) (lf 3318163) (lf 135253084520516) (lf 783713206178758790)) (node (lf 3154485289) (lf 1008922871206674499) (lf 3154485289) (lf 3154485289)) (node (lf 130306960629901) (lf 8265096200508301541416) (lf 130306960629901) (lf 130306960629901)) (node (lf 7449944167) (lf 6124958618387998687240) (lf 7449944167) (lf 7449944167))) (node (node (lf 118209782161559) (lf 918817891968114712) (lf 7674737348549831868472) (lf 118209782161559)) (node (lf 35737953443865) (lf 8265006119719660945432) (lf 35737953443865) (lf 35737953443865)) (node (lf 119311307415701) (lf 8265006131814288850990) (lf 119311307415701) (lf 119311307415701)) (node (lf 17248936145) (lf 6789041407241773760524) (lf 17248936145) (lf 17248936145))) (node (node (lf 10551960982613777399822) (lf 86866653634590) (lf 1153056760107286632) (lf 10551960982613777399822)) (node (lf 141300197728441) (lf 7527136358968959959068) (lf 141300197728441) (lf 141300197728441)) (node (lf 123709622509781) (lf 1008911876090347584) (lf 123709622509781) (lf 123709622509781)) (node (lf 17248936127) (lf 9002686725987477143566) (lf 17248936127) (lf 17248936127))))) (node (node (node (node (lf 1204359) (lf 3449251) (lf 7969822180245194080270) (lf 1204359)) (node (lf 125905692598437) (lf 94562496708652) (lf 125905692598437) (lf 125905692598437)) (node (lf 97926681079912863791333380) (lf 6346436652957855711262) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 778315) (lf 10402988040) (lf 778315) (lf 778315))) (node (node (lf 900803497552822404) (lf 3506497) (lf 135249997512726) (lf 900803497552822404)) (node (lf 3154485291) (lf 1008913531129298998) (lf 3154485291) (lf 3154485291)) (node (lf 114912455598217) (lf 7379472340983537303592) (lf 114912455598217) (lf 114912455598217)) (node (lf 1153045214564942032) (lf 2097307) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 14161191059) (lf 3342701) (lf 17181638744) (lf 14161191059)) (node (lf 93091568025198314593337380) (lf 7822131139562495524888) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 44535523156041) (lf 7527091331768779194412) (lf 44535523156041) (lf 44535523156041)) (node (lf 15638257865) (lf 127552476479496) (lf 15638257865) (lf 15638257865))) (node (node (lf 48932092846101) (lf 819744752848519196) (lf 1153030369411907652) (lf 48932092846101)) (node (lf 1564861) (lf 7379409283991684235292) (lf 1564861) (lf 1564861)) (node (lf 103367511432038939215151174) (lf 918839882200645684) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7852679253) (lf 134149814779916) (lf 7852679253) (lf 7852679253)))) (node (node (node (lf 2483200005) (lf 3277079) (lf 1153035863346249742) (lf 2483200005)) (node (lf 127005338443943) (lf 963864884029186092) (lf 127005338443943) (lf 127005338443943)) (node (lf 1630279) (lf 7822194193255813709854) (lf 1630279) (lf 1630279)) (node (lf 6510321741) (lf 882790748511567884) (lf 6510321741) (lf 6510321741))) (node (node (lf 42333143932939) (lf 3375437) (lf 135250937036836) (lf 42333143932939)) (node (lf 130303739125925) (lf 918844288233209928) (lf 130303739125925) (lf 130303739125925)) (node (lf 5302214667) (lf 900812289283096616) (lf 5302214667) (lf 5302214667)) (node (lf 1892515) (lf 1098979471933243419) (lf 1892515) (lf 1892515))) (node (node (lf 117108257235091) (lf 3187075) (lf 7969741127546529169444) (lf 117108257235091)) (node (lf 101717107859607) (lf 774702704026288152) (lf 101717107859607) (lf 101717107859607)) (node (lf 7718232147) (lf 918828887218683948) (lf 7718232147) (lf 7718232147)) (node (lf 7315693613) (lf 7231952413996934955016) (lf 7315693613) (lf 7315693613))) (node (node (lf 972861642219094152) (lf 954870333855924252) (lf 9002947965552190685254) (lf 972861642219094152)) (node (lf 4094074909) (lf 774704901304713244) (lf 4094074909) (lf 4094074909)) (node (lf 135804116066455) (lf 123151745400884) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577880247) (lf 8707691942095406694412) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 2617319431) (lf 3522847) (lf 127553281785876) (lf 2617319431)) (node (lf 2751782921) (lf 95662746656814) (lf 2751782921) (lf 2751782921)) (node (lf 44535120453701) (lf 86866653511710) (lf 44535120453701) (lf 44535120453701)) (node (lf 1826911) (lf 891797947900542990) (lf 1826911) (lf 1826911))) (node (node (lf 918828891447050372) (lf 3408215) (lf 129754720993336) (lf 918828891447050372)) (node (lf 7449468943) (lf 1008918477656555596) (lf 7449468943) (lf 7449468943)) (node (lf 114912724082885) (lf 8265006128515753967656) (lf 114912724082885) (lf 114912724082885)) (node (lf 6778560549) (lf 1062977065811017832) (lf 6778560549) (lf 6778560549))) (node (node (lf 47832447000599) (lf 756694357796782104) (lf 8707836071577133973542) (lf 47832447000599)) (node (lf 3825655861) (lf 954846689523826712) (lf 3825655861) (lf 3825655861)) (node (lf 102762974726248130400632852) (lf 1008901980485484590) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1958123) (lf 7969930263337716285448) (lf 1958123) (lf 1958123))) (node (node (lf 85837127663780156267462668) (lf 89620801290270) (lf 9076843033735778336848) (lf 85837127663780156267462668)) (node (lf 12953575607) (lf 8264925057125391384604) (lf 12953575607) (lf 12953575607)) (node (lf 48934106505241) (lf 8265096208204882935862) (lf 48934106505241) (lf 48934106505241)) (node (lf 1693418338862694456) (lf 8781623033578455236620) (lf 1693418338862694456) (lf 1693418338862694456)))) (node (node (node (lf 13355901063) (lf 3391797) (lf 7674737328758622568468) (lf 13355901063)) (node (lf 92919941079177) (lf 13086867508) (lf 92919941079177) (lf 92919941079177)) (node (lf 57730333810761) (lf 900806792127774750) (lf 57730333810761) (lf 57730333810761)) (node (lf 12986944728738600517712) (lf 11007123492) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 95668115988614) (lf 3473761) (lf 127556637229126) (lf 95668115988614)) (node (lf 532527) (lf 6198808653873847435288) (lf 532527) (lf 532527)) (node (lf 8707854109071898132620) (lf 7084333445201925619756) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449927751) (lf 8559928836122088685576) (lf 7449927751) (lf 7449927751))) (node (node (lf 118208171532423) (lf 954852741401444376) (lf 1153030368606601272) (lf 118208171532423)) (node (lf 106115288719529) (lf 8265042148516679974936) (lf 106115288719529) (lf 106115288719529)) (node (lf 134704470204565) (lf 918829986730311726) (lf 134704470204565) (lf 134704470204565)) (node (lf 17248886993) (lf 8559928838321111941132) (lf 17248886993) (lf 17248886993))) (node (node (lf 999903581552459926) (lf 963857187447791646) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 140750441922748) (lf 8265006121918684200988) (lf 140750441922748) (lf 140750441922748)) (node (lf 123709622509721) (lf 918844280381472840) (lf 123709622509721) (lf 123709622509721)) (node (lf 140753998954686) (lf 107761669537806) (lf 140753998954686) (lf 140753998954686))))) (node (node (node (node (lf 1335435) (lf 3383707) (lf 7674728318260832927758) (lf 1335435)) (node (lf 1026915284316102818) (lf 878307491996762156) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 112713432342661) (lf 7379454321087469649950) (lf 112713432342661) (lf 112713432342661)) (node (lf 1810643) (lf 936833943771676680) (lf 1810643) (lf 1810643))) (node (node (lf 900812294652502148) (lf 3195205) (lf 9002983967960930648086) (lf 900812294652502148)) (node (lf 11745452171) (lf 918839882200670272) (lf 11745452171) (lf 11745452171)) (node (lf 119311039013001) (lf 8264916056523206393896) (lf 119311039013001) (lf 119311039013001)) (node (lf 876647) (lf 891802896575283236) (lf 876647) (lf 876647))) (node (node (lf 7748434236364146507923) (lf 3285391) (lf 135255500439656) (lf 7748434236364146507923)) (node (lf 30239992635415) (lf 756688303771942936) (lf 30239992635415) (lf 30239992635415)) (node (lf 5436465225) (lf 8264961094718503436332) (lf 5436465225) (lf 5436465225)) (node (lf 15638012073) (lf 17180983304) (lf 15638012073) (lf 15638012073))) (node (node (lf 10330573028832560988168) (lf 864776894858919964) (lf 1153035866970128452) (lf 10330573028832560988168)) (node (lf 1564851) (lf 7895918118056491204636) (lf 1564851) (lf 1564851)) (node (lf 103367511432038939215052822) (lf 1008911876090232884) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 7852433461) (lf 7969732107153134878732) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 10000343173) (lf 3490073) (lf 1153040261392826382) (lf 10000343173)) (node (lf 127005875364007) (lf 95661001654307) (lf 127005875364007) (lf 127005875364007)) (node (lf 47834057990151) (lf 6715398556030482104350) (lf 47834057990151) (lf 47834057990151)) (node (lf 761941) (lf 1044920335097200652) (lf 761941) (lf 761941))) (node (node (lf 5167751181) (lf 3490125) (lf 108862791794726) (lf 5167751181)) (node (lf 130303739076749) (lf 954873085252239432) (lf 130303739076749) (lf 130303739076749)) (node (lf 1053954476615417994) (lf 963862685005807656) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1990819) (lf 972885282054144068) (lf 1990819) (lf 1990819))) (node (node (lf 117108257235077) (lf 3416479) (lf 1153012775078117412) (lf 117108257235077)) (node (lf 135801968418967) (lf 6715398552731947221016) (lf 135801968418967) (lf 135801968418967)) (node (lf 16309215443) (lf 954857684640317484) (lf 16309215443) (lf 16309215443)) (node (lf 15906726061) (lf 8560117987306438590472) (lf 15906726061) (lf 15906726061))) (node (node (lf 1269787) (lf 1008895937198424092) (lf 9002983994349209714758) (lf 1269787)) (node (lf 499741) (lf 7527046286976412385308) (lf 499741) (lf 499741)) (node (lf 9076770979996205891734) (lf 7379562420672666271798) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1112522164304265398) (lf 8560172032700990390284) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 4764852231) (lf 3260709) (lf 17181081620) (lf 4764852231)) (node (lf 57727112241161) (lf 100066497314868) (lf 57727112241161) (lf 57727112241161)) (node (lf 48933703852103) (lf 7084369466302363254814) (lf 48933703852103) (lf 48933703852103)) (node (lf 6376054863) (lf 1062934733740933134) (lf 6376054863) (lf 6376054863))) (node (node (lf 1171471) (lf 3539287) (lf 17181376568) (lf 1171471)) (node (lf 131403384971407) (lf 116561319460942) (lf 131403384971407) (lf 131403384971407)) (node (lf 130305886871693) (lf 7896107275837910876200) (lf 130305886871693) (lf 130305886871693)) (node (lf 15638241445) (lf 5239505895649074839560) (lf 15638241445) (lf 15638241445))) (node (node (lf 87421443301523) (lf 89620398637080) (lf 1153055656166457382) (lf 87421443301523)) (node (lf 31339772715033) (lf 7379517368183718068248) (lf 31339772715033) (lf 31339772715033)) (node (lf 134704738771155) (lf 819750794927980590) (lf 134704738771155) (lf 134704738771155)) (node (lf 1958063) (lf 8707836055084459556872) (lf 1958063) (lf 1958063))) (node (node (lf 990878240020267148) (lf 878301993499017246) (lf 9003056061838852423768) (lf 990878240020267148)) (node (lf 12819292335) (lf 918820090991247388) (lf 12819292335) (lf 12819292335)) (node (lf 5973385289) (lf 7822320312737077985344) (lf 5973385289) (lf 5973385289)) (node (lf 208914994790492) (lf 1153051256375050252) (lf 208914994790492) (lf 208914994790492)))) (node (node (node (lf 2751668233) (lf 3408183) (lf 9002983966861419020308) (lf 2751668233)) (node (lf 128104447402121) (lf 117658683621428) (lf 128104447402121) (lf 128104447402121)) (node (lf 99135164195684672269221896) (lf 918821190637289502) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1585320401457315920) (lf 13288824902) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 5435940877) (lf 3162467) (lf 135253218738246) (lf 5435940877)) (node (lf 1369129474180087848) (lf 7084252369413516525592) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 61028331806791) (lf 7895990184446622285868) (lf 61028331806791) (lf 61028331806791)) (node (lf 16577798375) (lf 6051198663690790535176) (lf 16577798375) (lf 16577798375))) (node (node (lf 7896026205551489900690) (lf 1008913529116033048) (lf 9076734934150581715000) (lf 7896026205551489900690)) (node (lf 864792845495894168) (lf 954846689524039704) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 9002984002601856041108) (lf 954858784151945262) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 140753462165712) (lf 1153002877862707212) (lf 140753462165712) (lf 140753462165712))) (node (node (lf 303139) (lf 878296496611885096) (lf 303139) (lf 303139)) (node (lf 581699) (lf 7896107269240841109532) (lf 581699) (lf 581699)) (node (lf 119311307448473) (lf 8265096218100487585864) (lf 119311307448473) (lf 119311307448473)) (node (lf 2105537) (lf 127552879132686) (lf 2105537) (lf 2105537)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3195139) (lf 17181032462) (lf 77978150488493595035746308)) (node (lf 1466531) (lf 878307491728326696) (lf 1466531) (lf 1466531)) (node (lf 1663171) (lf 8265060165114212745244) (lf 1663171) (lf 1663171)) (node (lf 977398781112287384) (lf 8265096220299510841420) (lf 977398781112287384) (lf 977398781112287384))) (node (node (lf 110511187370119) (lf 3359035) (lf 101165136543766) (lf 110511187370119)) (node (lf 828755251310133384) (lf 878307492667850806) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 119311039013063) (lf 1008893184392675358) (lf 119311039013063) (lf 119311039013063)) (node (lf 123709890961617) (lf 15838961772) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 5435924489) (lf 3211625) (lf 130855843250256) (lf 5435924489)) (node (lf 16308920467) (lf 6346391613663047041048) (lf 16308920467) (lf 16308920467)) (node (lf 100949364644900102929465414) (lf 918828887084269612) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16040911015) (lf 90169080578056) (lf 16040911015) (lf 16040911015))) (node (node (lf 31337759301653) (lf 878296495806578716) (lf 9003056044246666379320) (lf 31337759301653)) (node (lf 105565532782744) (lf 8265105198911463276568) (lf 105565532782744) (lf 105565532782744)) (node (lf 65426915254343) (lf 864791188308672564) (lf 65426915254343) (lf 65426915254343)) (node (lf 16443662547) (lf 101164465455116) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 1089541) (lf 3457291) (lf 7969885230639977381902) (lf 1089541)) (node (lf 30239724216359) (lf 918828892922937388) (lf 30239724216359) (lf 30239724216359)) (node (lf 125907840311429) (lf 6420241643651337650206) (lf 125907840311429) (lf 125907840311429)) (node (lf 1826971) (lf 698139315498287116) (lf 1826971) (lf 1826971))) (node (node (lf 11476770955) (lf 3211591) (lf 107763145932836) (lf 11476770955)) (node (lf 3020251173) (lf 954868679756505152) (lf 3020251173) (lf 3020251173)) (node (lf 8560226109437932765320) (lf 7527055300772736909352) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1925349) (lf 882796796832153638) (lf 1925349) (lf 1925349))) (node (node (lf 29139004497941) (lf 3277175) (lf 134156391448686) (lf 29139004497941)) (node (lf 93696104730989123407855638) (lf 8264898033328603856920) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123709085556937) (lf 7896071249239915102252) (lf 123709085556937) (lf 123709085556937)) (node (lf 15906726059) (lf 9002749773083725561864) (lf 15906726059) (lf 15906726059))) (node (node (lf 101715094462601) (lf 918823944650850332) (lf 9076770969544670511172) (lf 101715094462601)) (node (lf 855787295240175770) (lf 7084306414808068325404) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 122610110881943) (lf 1008916274136809524) (lf 122610110881943) (lf 122610110881943)) (node (lf 134706416615636) (lf 7969741114352389636108) (lf 134706416615636) (lf 134706416615636)))) (node (node (node (lf 13221601413) (lf 3473693) (lf 1153003977911222292) (lf 13221601413)) (node (lf 8486322024707295297670) (lf 864786790463569966) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 118210990497927) (lf 7822203200455068467230) (lf 118210990497927) (lf 118210990497927)) (node (lf 15101305045) (lf 140747891376140) (lf 15101305045) (lf 15101305045))) (node (node (lf 112711552835723) (lf 3539279) (lf 135251071254566) (lf 112711552835723)) (node (lf 1062952877763625100) (lf 112155421147203) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 59928820162629) (lf 7896026211044618059816) (lf 59928820162629) (lf 59928820162629)) (node (lf 7047258181) (lf 972886381565771846) (lf 7047258181) (lf 7047258181))) (node (node (lf 954846693886673028) (lf 3383707) (lf 8560262117887677497380) (lf 954846693886673028)) (node (lf 9076653869361651925142) (lf 7895990173451506008088) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 46734814781461) (lf 819750793317351470) (lf 46734814781461) (lf 46734814781461)) (node (lf 1957999) (lf 7969876220142187741192) (lf 1957999) (lf 1957999))) (node (node (lf 1269907) (lf 774708756708950046) (lf 8560262142076933308496) (lf 1269907)) (node (lf 1564735) (lf 783712100559470620) (lf 1564735) (lf 1564735)) (node (lf 48934106603593) (lf 918834384776822838) (lf 48934106603593) (lf 48934106603593)) (node (lf 7986815033) (lf 9002902897670079692812) (lf 7986815033) (lf 7986815033)))) (node (node (node (lf 10134560903) (lf 3227943) (lf 8560117993903508357140) (lf 10134560903)) (node (lf 57728185999397) (lf 107215269134388) (lf 57728185999397) (lf 57728185999397)) (node (lf 57729259986953) (lf 8264961087021922041886) (lf 57729259986953) (lf 57729259986953)) (node (lf 15101321375) (lf 738675560972320788) (lf 15101321375) (lf 15101321375))) (node (node (lf 43433863667727) (lf 3473755) (lf 129755526299716) (lf 43433863667727)) (node (lf 1071952929991475342) (lf 963886879429279828) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 130306155323533) (lf 954855485617061928) (lf 130306155323533) (lf 130306155323533)) (node (lf 16443547813) (lf 8559919828922833928200) (lf 16443547813) (lf 16443547813))) (node (node (lf 118208171548823) (lf 878307490654584856) (lf 9002893914660080746552) (lf 118208171548823)) (node (lf 31339638497305) (lf 864774696573861912) (lf 31339638497305) (lf 31339638497305)) (node (lf 134705007239381) (lf 864786791201767470) (lf 134705007239381) (lf 134705007239381)) (node (lf 16040960209) (lf 1153049057083326472) (lf 16040960209) (lf 16040960209))) (node (node (lf 10551816850382935736334) (lf 918821190502998046) (lf 1153055659521900632) (lf 10551816850382935736334)) (node (lf 1564831) (lf 819740899323330588) (lf 1564831) (lf 1564831)) (node (lf 6510288921) (lf 8265060184905422045248) (lf 6510288921) (lf 6510288921)) (node (lf 17249001711) (lf 7674521152677973508110) (lf 17249001711) (lf 17249001711))))) (node (node (node (node (lf 1335429) (lf 3326211) (lf 1153012773601722382) (lf 1335429)) (node (lf 88255274378863047984037892) (lf 783720904101576748) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 42336097181701) (lf 7896161312436369653788) (lf 42336097181701) (lf 42336097181701)) (node (lf 761939) (lf 8265105231896812109908) (lf 761939) (lf 761939))) (node (node (lf 110512261111941) (lf 3375425) (lf 118757322850326) (lf 110512261111941)) (node (lf 1044936279962468488) (lf 954863182198366262) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 128106595147913) (lf 774711498374479912) (lf 128106595147913) (lf 128106595147913)) (node (lf 9445746397716005191888) (lf 16509747227) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 1543675923) (lf 3195245) (lf 127557845188696) (lf 1543675923)) (node (lf 64325255864357) (lf 7379409281792660979736) (lf 64325255864357) (lf 64325255864357)) (node (lf 100949364644900102929432590) (lf 1008900880973856812) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1908841) (lf 108860778528776) (lf 1908841) (lf 1908841))) (node (node (lf 48932092846103) (lf 89620667072540) (lf 7969885260326791331908) (lf 48932092846103)) (node (lf 516147) (lf 711654506521411612) (lf 516147) (lf 516147)) (node (lf 47834326425623) (lf 963870381587218484) (lf 47834326425623) (lf 47834326425623)) (node (lf 1108019665060905138) (lf 118756651761676) (lf 1108019665060905138) (lf 1108019665060905138)))) (node (node (node (lf 1409392645) (lf 3195157) (lf 7969930266636251168782) (lf 1409392645)) (node (lf 88859811120685952352403462) (lf 107213927071788) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8412634141899923931268) (lf 7379472335485979164702) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 999920077649821850) (lf 738675560435449868) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 7453250302387237781643) (lf 3408201) (lf 127554355527716) (lf 7453250302387237781643)) (node (lf 7315234853) (lf 1008911876090257472) (lf 7315234853) (lf 7315234853)) (node (lf 1663051) (lf 8264925063722461151272) (lf 1663051) (lf 1663051)) (node (lf 1925351) (lf 1062940781927301158) (lf 1925351) (lf 1925351))) (node (node (lf 46732801187861) (lf 3449251) (lf 17181868148) (lf 46732801187861)) (node (lf 135802102669491) (lf 7084324427007554584600) (lf 135802102669491) (lf 135802102669491)) (node (lf 123159329734856) (lf 7822320301741961707564) (lf 123159329734856) (lf 123159329734856)) (node (lf 7315742797) (lf 8560036922513145774088) (lf 7315742797) (lf 7315742797))) (node (node (lf 119307280490633) (lf 107212853329948) (lf 1153055658179723332) (lf 119307280490633)) (node (lf 4362575901) (lf 7822176177757792567324) (lf 4362575901) (lf 4362575901)) (node (lf 135804116164807) (lf 1008918473160097844) (lf 135804116164807) (lf 135804116164807)) (node (lf 7986667575) (lf 7674674273965792755724) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1105927) (lf 3408159) (lf 108861583835156) (lf 1105927)) (node (lf 22542605918217) (lf 918829986596020270) (lf 22542605918217) (lf 22542605918217)) (node (lf 8486466154191170060422) (lf 864777994169122846) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 14832803997) (lf 738675560569667598) (lf 14832803997) (lf 14832803997))) (node (node (lf 112711552966797) (lf 3473749) (lf 114361557975096) (lf 112711552966797)) (node (lf 7449468971) (lf 954875284275494988) (lf 7449468971) (lf 7449468971)) (node (lf 100344237589254090412032012) (lf 864783492666884136) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7315693605) (lf 1098987168514752539) (lf 7315693605) (lf 7315693605))) (node (node (lf 47830433718291) (lf 878287699444989976) (lf 8560118003799113007142) (lf 47830433718291)) (node (lf 1515577) (lf 900803493190074392) (lf 1515577) (lf 1515577)) (node (lf 64327135043605) (lf 95662746533934) (lf 64327135043605) (lf 64327135043605)) (node (lf 13503516619794991923246) (lf 7969885227341442498568) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 10478164980977407000588) (lf 783713201077731358) (lf 9076770976141740277840) (lf 10478164980977407000588)) (node (lf 4228309039) (lf 7527055294175667142684) (lf 4228309039) (lf 4228309039)) (node (lf 6510288983) (lf 954863182198456374) (lf 6510288983) (lf 6510288983)) (node (lf 7852466233) (lf 1153035863212032012) (lf 7852466233) (lf 7852466233)))) (node (node (node (lf 11208351879) (lf 3244337) (lf 7674728321559367811092) (lf 11208351879)) (node (lf 7046766601) (lf 112155286855732) (lf 7046766601) (lf 7046766601)) (node (lf 57730333745221) (lf 7822284265248361283614) (lf 57730333745221) (lf 57730333745221)) (node (lf 1843297) (lf 972862741596012564) (lf 1843297) (lf 1843297))) (node (node (lf 86871016292486) (lf 3375457) (lf 17181474884) (lf 86871016292486)) (node (lf 385069) (lf 1008922877850550356) (lf 385069) (lf 385069)) (node (lf 8707854109071898132676) (lf 8265105207707556298792) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7047274567) (lf 7231763262812585050120) (lf 7047274567) (lf 7047274567))) (node (node (lf 100615985488019) (lf 918841536568459288) (lf 7969885253729721565240) (lf 100615985488019)) (node (lf 4362543145) (lf 900803493592891416) (lf 4362543145) (lf 4362543145)) (node (lf 134704738771093) (lf 7527172397661583638574) (lf 134704738771093) (lf 134704738771093)) (node (lf 17248919785) (lf 7231763265011608305676) (lf 17248919785) (lf 17248919785))) (node (node (lf 86441664369572064459407374) (lf 107212987547678) (lf 1153056760912593012) (lf 86441664369572064459407374)) (node (lf 106115624304824) (lf 864776895597117468) (lf 106115624304824) (lf 106115624304824)) (node (lf 119311441764553) (lf 7896161332227578953792) (lf 119311441764553) (lf 119311441764553)) (node (lf 16577847519) (lf 90169483231246) (lf 16577847519) (lf 16577847519))))) (node (node (node (node (lf 1335431) (lf 3482023) (lf 9002839848374808018958) (lf 1335431)) (node (lf 125905424130181) (lf 819749701120606252) (lf 125905424130181) (lf 125905424130181)) (node (lf 97926681115941660810297348) (lf 6420223629252828135454) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 680011) (lf 738675560167014408) (lf 680011) (lf 680011))) (node (node (lf 900812293645844612) (lf 3522881) (lf 8781397859094644441110) (lf 900812293645844612)) (node (lf 11745468587) (lf 900825483422752832) (lf 11745468587) (lf 11745468587)) (node (lf 128107668906181) (lf 7527046293573482151976) (lf 128107668906181) (lf 128107668906181)) (node (lf 1153045214564909264) (lf 747687708499165220) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 12013723795) (lf 3162479) (lf 129757942218856) (lf 12013723795)) (node (lf 93091568025198314593337364) (lf 7895918115857467949080) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 53331750412365) (lf 819749695416352812) (lf 53331750412365) (lf 53331750412365)) (node (lf 15638257833) (lf 129751499767816) (lf 15638257833) (lf 15638257833))) (node (node (lf 48932092846089) (lf 819740898585133084) (lf 7969930296323065118788) (lf 48932092846089)) (node (lf 1548467) (lf 7526983236581629083676) (lf 1548467) (lf 1548467)) (node (lf 103366625961301253300994070) (lf 105558351282228) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 958549) (lf 135249326424076) (lf 958549) (lf 958549)))) (node (node (node (lf 4630683653) (lf 3375385) (lf 8560262105793049591822) (lf 4630683653)) (node (lf 100616656707719) (lf 1008900885470511148) (lf 100616656707719) (lf 100616656707719)) (node (lf 47834058006599) (lf 7895981169550786134046) (lf 47834058006599) (lf 47834058006599)) (node (lf 794717) (lf 891797947766325260) (lf 794717) (lf 794717))) (node (node (lf 1946263557) (lf 3391821) (lf 17181212708) (lf 1946263557)) (node (lf 130303739125901) (lf 109956397858883) (lf 130303739125901) (lf 130303739125901)) (node (lf 15772262603) (lf 918826688061014056) (lf 15772262603) (lf 15772262603)) (node (lf 1990891) (lf 1098979474550980664) (lf 1990891) (lf 1990891))) (node (node (lf 117108525670547) (lf 3219847) (lf 8560036937906308562980) (lf 117108525670547)) (node (lf 135802102669479) (lf 7895981166252251250712) (lf 135802102669479) (lf 135802102669479)) (node (lf 14430150867) (lf 7822338316140471222316) (lf 14430150867) (lf 14430150867)) (node (lf 7315497005) (lf 7305739390291907379208) (lf 7315497005) (lf 7315497005))) (node (node (lf 972878684850667668) (lf 963859940924637212) (lf 1153035867104346182) (lf 972878684850667668)) (node (lf 499765) (lf 6715389547731715719196) (lf 499765) (lf 499765)) (node (lf 9076798002144061571270) (lf 963886874261880884) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577781975) (lf 9002839847275296391180) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 4764803079) (lf 3178789) (lf 129752305074196) (lf 4764803079)) (node (lf 7046766631) (lf 107214061289518) (lf 7046766631) (lf 7046766631)) (node (lf 48933166964805) (lf 954849988058710046) (lf 48933166964805) (lf 48933166964805)) (node (lf 6510338135) (lf 936833944174329870) (lf 6510338135) (lf 6510338135))) (node (node (lf 918828892453707914) (lf 3424599) (lf 130854232637496) (lf 918828892453707914)) (node (lf 61026049777679) (lf 1008918473160097859) (lf 61026049777679) (lf 61026049777679)) (node (lf 130306155323595) (lf 7527172394363048755240) (lf 130306155323595) (lf 130306155323595)) (node (lf 15906709733) (lf 1071986464089030764) (lf 15906709733) (lf 15906709733))) (node (node (lf 47832446984211) (lf 774708756306296856) (lf 8781623047872106397734) (lf 47832446984211)) (node (lf 35737953558569) (lf 963853888912785432) (lf 35737953558569) (lf 35737953558569)) (node (lf 102762974708232082422267924) (lf 7084369475098456277038) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16040943791) (lf 8560226073697495678984) (lf 16040943791) (lf 16040943791))) (node (node (lf 103914386137229) (lf 86865915314206) (lf 1153055658985029712) (lf 103914386137229)) (node (lf 12953575599) (lf 819740897712701468) (lf 12953575599) (lf 12953575599)) (node (lf 5973401625) (lf 8265105215404137693238) (lf 5973401625) (lf 5973401625)) (node (lf 13872483031964266987576) (lf 9002983962463372509196) (lf 13872483031964266987576) (lf 13872483031964266987576)))) (node (node (node (lf 13356032135) (lf 3424565) (lf 7969885233938512265236) (lf 13356032135)) (node (lf 128104447402149) (lf 116559171977268) (lf 128104447402149) (lf 128104447402149)) (node (lf 48933703852041) (lf 7822320294045380313118) (lf 48933703852041) (lf 48933703852041)) (node (lf 12986944728738600517712) (lf 13153894427) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 783713206178758790) (lf 3490145) (lf 129755660517446) (lf 783713206178758790)) (node (lf 368681) (lf 6346382606463792283672) (lf 368681) (lf 368681)) (node (lf 8707854107422429315212) (lf 7527055302971760164908) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449927719) (lf 8781289765007005958152) (lf 7449927719) (lf 7449927719))) (node (node (lf 118209782210711) (lf 954846689523949592) (lf 7969930289725995352120) (lf 118209782210711)) (node (lf 106115288719513) (lf 918817892102406168) (lf 106115288719513) (lf 106115288719513)) (node (lf 9003002018649834406084) (lf 7822338317239982850094) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 140753462198504) (lf 8707502790911056789516) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 999903581552459918) (lf 1008893184392585246) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 140750441922744) (lf 7527172387765978988572) (lf 140750441922744) (lf 140750441922744)) (node (lf 119311441666201) (lf 7822338331533634011208) (lf 119311441666201) (lf 119311441666201)) (node (lf 140753462083774) (lf 108861181181966) (lf 140753462083774) (lf 140753462083774))))) (node (node (node (node (lf 1597579) (lf 3178761) (lf 7969876223440722624526) (lf 1597579)) (node (lf 8412490009117514285188) (lf 900814494413422636) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 125908377215173) (lf 756691604051656734) (lf 125908377215173) (lf 125908377215173)) (node (lf 1810635) (lf 972862740790706184) (lf 1810635) (lf 1810635))) (node (node (lf 1138699) (lf 3260741) (lf 1153040261929697302) (lf 1138699)) (node (lf 15772016811) (lf 918841539252813888) (lf 15772016811) (lf 15772016811)) (node (lf 128107132035209) (lf 783718697629237288) (lf 128107132035209) (lf 128107132035209)) (node (lf 843843) (lf 972867689868099620) (lf 843843) (lf 843843))) (node (node (lf 1220629) (lf 3309935) (lf 17181769832) (lf 1220629)) (node (lf 34638307581975) (lf 6715371531134182948888) (lf 34638307581975) (lf 34638307581975)) (node (lf 6510223439) (lf 7379562415175108132908) (lf 6510223439) (lf 6510223439)) (node (lf 1049465172316979368) (lf 6125057697579801018376) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 10330573028832560971784) (lf 878307490923020316) (lf 8560262135479863541828) (lf 10330573028832560971784)) (node (lf 1564843) (lf 8264852999531353325596) (lf 1564843) (lf 1564843)) (node (lf 103367511432038389123694614) (lf 918844280247222324) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 134706416615636) (lf 8707601870102859120652) (lf 134706416615636) (lf 134706416615636)))) (node (node (node (lf 11074084997) (lf 3522841) (lf 1153049057485979662) (lf 11074084997)) (node (lf 6715398561535624495238) (lf 95668450787374) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 98531217785703672605851654) (lf 7084333437505344225310) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6241820701) (lf 1062934733606715404) (lf 6241820701) (lf 6241820701))) (node (node (lf 42333143932933) (lf 3359055) (lf 114360350015526) (lf 42333143932933)) (node (lf 846771849111306380) (lf 963880277192015939) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1679437) (lf 1008898681950601256) (lf 1679437) (lf 1679437)) (node (lf 8929278100447367282850) (lf 1044942876092203076) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 117108525670533) (lf 3441021) (lf 8560118002699601379364) (lf 117108525670533)) (node (lf 135802505322663) (lf 7084333434206809341976) (lf 135802505322663) (lf 135802505322663)) (node (lf 14430134419) (lf 963864884029276204) (lf 14430134419) (lf 14430134419)) (node (lf 15906676941) (lf 9002839845076273135624) (lf 15906676941) (lf 15906676941))) (node (node (lf 237595) (lf 1008892084880957468) (lf 1153040265150922822) (lf 237595)) (node (lf 12953559213) (lf 774704903049543708) (lf 12953559213) (lf 12953559213)) (node (lf 9076798002144061472918) (lf 7527136373262611120182) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7986913385) (lf 8707745985290935238668) (lf 7986913385) (lf 7986913385)))) (node (node (node (lf 2617434119) (lf 3309861) (lf 7305649324896429572116) (lf 2617434119)) (node (lf 3825541157) (lf 100060054863924) (lf 3825541157) (lf 3825541157)) (node (lf 57729796874311) (lf 7527091324072197799966) (lf 57729796874311) (lf 57729796874311)) (node (lf 6376054815) (lf 1071941932995690510) (lf 6376054815) (lf 6376054815))) (node (node (lf 3154239499) (lf 3211609) (lf 108864805060676) (lf 3154239499)) (node (lf 131404458746023) (lf 117658683621454) (lf 131404458746023) (lf 131404458746023)) (node (lf 121510062301381) (lf 8265042157312772997160) (lf 121510062301381) (lf 121510062301381)) (node (lf 16443613413) (lf 76974940848136) (lf 16443613413) (lf 16443613413))) (node (node (lf 100615582834835) (lf 83567380430872) (lf 7305793459875714990136) (lf 100615582834835)) (node (lf 3825655849) (lf 7527091320773662916632) (lf 3825655849) (lf 3825655849)) (node (lf 119311307530389) (lf 7896026214343152943150) (lf 119311307530389) (lf 119311307530389)) (node (lf 16040943791) (lf 8781623031379431981064) (lf 16040943791) (lf 16040943791))) (node (node (lf 990895282651873428) (lf 864777994370547742) (lf 1153049062452035672) (lf 990895282651873428)) (node (lf 12819292319) (lf 85767141883932) (lf 12819292319) (lf 12819292319)) (node (lf 48933972287513) (lf 7896107289032050409536) (lf 48933972287513) (lf 48933972287513)) (node (lf 208914994790460) (lf 81373390077966) (lf 208914994790460) (lf 208914994790460)))) (node (node (node (lf 4899151881) (lf 3424567) (lf 9076770943156391444500) (lf 4899151881)) (node (lf 101716168319113) (lf 117653516083252) (lf 101716168319113) (lf 101716168319113)) (node (lf 114912455614661) (lf 7896125284738862252062) (lf 114912455614661) (lf 114912455614661)) (node (lf 1585320401323098192) (lf 13959913552) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 122889) (lf 3195235) (lf 17181491270) (lf 122889)) (node (lf 1466419) (lf 7379400274593406222360) (lf 1466419) (lf 1466419)) (node (lf 44535523106831) (lf 8264925065921484406828) (lf 44535523106831) (lf 44535523106831)) (node (lf 15638257863) (lf 6124985639985762959368) (lf 15638257863) (lf 15638257863))) (node (node (lf 7896026202252887867526) (lf 734173611149213724) (lf 1153035866164822072) (lf 7896026202252887867526)) (node (lf 105565532897448) (lf 963853888912998424) (lf 105565532897448) (lf 105565532897448)) (node (lf 9003002017000365523092) (lf 963865983540903982) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 140753327947984) (lf 82472767504396) (lf 140753327947984) (lf 140753327947984))) (node (node (lf 319523) (lf 878297596123529256) (lf 319523) (lf 319523)) (node (lf 614467) (lf 8265042150715703230492) (lf 614467) (lf 614467)) (node (lf 123709622395033) (lf 8265105225299742343240) (lf 123709622395033) (lf 123709622395033)) (node (lf 17248821441) (lf 129751902421006) (lf 17248821441) (lf 17248821441)))))) (node (node (node (node (node (lf 1106053) (lf 3219847) (lf 7305658328797149446158) (lf 1106053)) (node (lf 1351717) (lf 900812289282998307) (lf 1351717) (lf 1351717)) (node (lf 1728707) (lf 954848888547295260) (lf 1728707) (lf 1728707)) (node (lf 1008925627905540248) (lf 8265105227498765598796) (lf 1008925627905540248) (lf 1008925627905540248))) (node (node (lf 110512261111943) (lf 3391803) (lf 107762206408726) (lf 110512261111943)) (node (lf 1044936279962468516) (lf 100060793167926) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 128107132035271) (lf 8265096195010743402526) (lf 128107132035271) (lf 128107132035271)) (node (lf 141302345474265) (lf 15973179502) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 663565) (lf 3260777) (lf 134154378182736) (lf 663565)) (node (lf 1089971177395601554) (lf 6420178589958019465240) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 100948774286038799349235726) (lf 94563234906156) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16577781959) (lf 91268592222216) (lf 16577781959) (lf 16577781959))) (node (node (lf 48929945346069) (lf 783715955829489692) (lf 9076897063737167347768) (lf 48929945346069)) (node (lf 516157) (lf 6198817663272125448220) (lf 516157) (lf 516157)) (node (lf 48934106488855) (lf 918834384642424884) (lf 48934106488855) (lf 48934106488855)) (node (lf 16443662515) (lf 107761535320076) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 1409359877) (lf 3375377) (lf 8560181040999756775438) (lf 1409359877)) (node (lf 88859811120685952419553314) (lf 918841537910636588) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 125908377182341) (lf 774706000816341022) (lf 125908377182341) (lf 125908377182341)) (node (lf 1728715) (lf 698140415009931276) (lf 1728715) (lf 1728715))) (node (node (lf 13624254603) (lf 3293511) (lf 108862657576996) (lf 13624254603)) (node (lf 59926403964965) (lf 954870336271843392) (lf 59926403964965) (lf 59926403964965)) (node (lf 8560262138234951729288) (lf 783718699374067752) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1990885) (lf 891803996086911014) (lf 1990885) (lf 1990885))) (node (node (lf 46731190542357) (lf 3375481) (lf 135255903092846) (lf 46731190542357)) (node (lf 93696104703966975552176150) (lf 6420241640352802766872) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14027432137) (lf 8265006130714777223212) (lf 14027432137) (lf 14027432137)) (node (lf 16040943819) (lf 1153011673687425032) (lf 16040943819) (lf 16040943819))) (node (node (lf 119307280507017) (lf 918820090991370268) (lf 1153040265016705092) (lf 119307280507017)) (node (lf 1548349) (lf 7379454319987958022172) (lf 1548349) (lf 1548349)) (node (lf 135804250415303) (lf 112155421147188) (lf 135804250415303) (lf 135804250415303)) (node (lf 16443539668) (lf 8707610877302113878028) (lf 16443539668) (lf 16443539668)))) (node (node (node (lf 11074183301) (lf 3490077) (lf 91269397528596) (lf 11074183301)) (node (lf 1384489) (lf 878307492130979886) (lf 1384489) (lf 1384489)) (node (lf 1035945575462789314) (lf 7895990176750040891422) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15101305037) (lf 698139315632504846) (lf 15101305037) (lf 15101305037))) (node (node (lf 95118293049477) (lf 3375445) (lf 17181229094) (lf 95118293049477)) (node (lf 1433647) (lf 112163272900684) (lf 1433647) (lf 1433647)) (node (lf 44535388872717) (lf 8264961092519480180776) (lf 44535388872717) (lf 44535388872717)) (node (lf 7047258149) (lf 1044943975603830854) (lf 7047258149) (lf 7047258149))) (node (node (lf 954848892909928580) (lf 10939293748) (lf 8707836070477622345764) (lf 954848892909928580)) (node (lf 9076626847213796245654) (lf 8264925054926368129048) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 64327403610181) (lf 864786790262145070) (lf 64327403610181) (lf 64327403610181)) (node (lf 61029808201775) (lf 8560172030501967134728) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 1269899) (lf 774706001822973982) (lf 8707836094666878156880) (lf 1269899)) (node (lf 4362592311) (lf 6715398554930970476572) (lf 4362592311) (lf 4362592311)) (node (lf 5973401685) (lf 7822338321638029361206) (lf 5973401685) (lf 5973401685)) (node (lf 7986683961) (lf 1153030365653811212) (lf 7986683961) (lf 7986683961)))) (node (node (node (lf 11208302727) (lf 3260711) (lf 9002839851673342902292) (lf 11208302727)) (node (lf 57727112224777) (lf 109955995041827) (lf 57727112224777) (lf 57727112224777)) (node (lf 48933703852101) (lf 7379562407478526738462) (lf 48933703852101) (lf 48933703852101)) (node (lf 1827031) (lf 747682760227078164) (lf 1827031) (lf 1827031))) (node (node (lf 96217938911371) (lf 3490139) (lf 130855037943876) (lf 96217938911371)) (node (lf 1071961176664260750) (lf 963886874261880899) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 121509793800333) (lf 963862685006020648) (lf 121509793800333) (lf 121509793800333)) (node (lf 15369543845) (lf 1152998479547695112) (lf 15369543845) (lf 15369543845))) (node (node (lf 100615582834823) (lf 900803493190197272) (lf 9076680890955053170744) (lf 100615582834823)) (node (lf 3825639465) (lf 7822284261949826400280) (lf 3825639465) (lf 3825639465)) (node (lf 121510599237781) (lf 7822284274044454305838) (lf 121510599237781) (lf 121510599237781)) (node (lf 17248936169) (lf 78074720927756) (lf 17248936169) (lf 17248936169))) (node (node (lf 10551960965571011592206) (lf 918841536971112478) (lf 1153056759033544792) (lf 10551960965571011592206)) (node (lf 1581121) (lf 8264961085922410414108) (lf 1581121) (lf 1581121)) (node (lf 5973286937) (lf 954868679756595264) (lf 5973286937) (lf 5973286937)) (node (lf 17249001695) (lf 7969669057857863204878) (lf 17249001695) (lf 17249001695))))) (node (node (node (node (lf 1597573) (lf 3350935) (lf 7305739393590442262542) (lf 1597573)) (node (lf 88255274414891845003001860) (lf 878297596391964716) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 97926681115943860034904130) (lf 8265096193911231774748) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 761883) (lf 698134917183275016) (lf 761883) (lf 761883))) (node (node (lf 110512261243017) (lf 3408193) (lf 127553416003606) (lf 110512261243017)) (node (lf 1044936279962452104) (lf 963870381587324982) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 119311039013061) (lf 6715389554328785485864) (lf 119311039013061) (lf 119311039013061)) (node (lf 1013431976714764496) (lf 16510050422) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 10134659219) (lf 3244397) (lf 134154915053656) (lf 10134659219)) (node (lf 64325255864341) (lf 7526983234382605828120) (lf 64325255864341) (lf 64325255864341)) (node (lf 100949364644899552838074382) (lf 7084369473998944649260) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7047028777) (lf 114358336749576) (lf 7047028777) (lf 7047028777))) (node (node (lf 31337759285257) (lf 85766403686428) (lf 8560181070686570725444) (lf 31337759285257)) (node (lf 516123) (lf 6715326497336932417564) (lf 516123) (lf 516123)) (node (lf 52232641372183) (lf 1008906378532012084) (lf 52232641372183) (lf 52232641372183)) (node (lf 2007157) (lf 127552744914956) (lf 2007157) (lf 2007157)))) (node (node (node (lf 2483134469) (lf 3277077) (lf 8560226076996030562318) (lf 2483134469)) (node (lf 100617059377319) (lf 954857684640227372) (lf 100617059377319) (lf 100617059377319)) (node (lf 8412670170696942895236) (lf 7527046288075924013086) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1810525) (lf 747682759690207244) (lf 1810525) (lf 1810525))) (node (node (lf 1155085) (lf 3457353) (lf 129753378816036) (lf 1155085)) (node (lf 7315234829) (lf 1008913531800387648) (lf 7315234829) (lf 7315234829)) (node (lf 5302231115) (lf 819747494782468136) (lf 5302231115) (lf 5302231115)) (node (lf 1990887) (lf 1071947981182058534) (lf 1990887) (lf 1990887))) (node (node (lf 83418980840614172431630340) (lf 3506553) (lf 17181884534) (lf 83418980840614172431630340)) (node (lf 105015777091751) (lf 7379472332187444281368) (lf 105015777091751) (lf 105015777091751)) (node (lf 1728595) (lf 7896107278036934131756) (lf 1728595) (lf 1728595)) (node (lf 7315742765) (lf 9002758780282980319240) (lf 7315742765) (lf 7315742765))) (node (node (lf 119309428007061) (lf 954852741669879836) (lf 7969930297422576746566) (lf 119309428007061)) (node (lf 532541) (lf 8264898035527627112476) (lf 532541) (lf 532541)) (node (lf 135804116164759) (lf 116553870327860) (lf 135804116164759) (lf 135804116164759)) (node (lf 13798700558169410289718) (lf 7969822179145682452492) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 1006706695) (lf 3440927) (lf 114359142055956) (lf 1006706695)) (node (lf 57727112241189) (lf 918841538044854318) (lf 57727112241189) (lf 57727112241189)) (node (lf 1035945575395639430) (lf 900806791724957726) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 14832738461) (lf 747682759824424974) (lf 14832738461) (lf 14832738461))) (node (node (lf 774704907278172292) (lf 3539285) (lf 118759604551736) (lf 774704907278172292)) (node (lf 3154436111) (lf 963882476215304259) (lf 3154436111) (lf 3154436111)) (node (lf 100344827939109294114947084) (lf 7822284270745919422504) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7852564549) (lf 1071971070926241872) (lf 7852564549) (lf 7852564549))) (node (node (lf 30238650343447) (lf 734173610880778264) (lf 7969876236634862157862) (lf 30238650343447)) (node (lf 35737953558581) (lf 918817891967991832) (lf 35737953558581) (lf 35737953558581)) (node (lf 102762974726248130400632900) (lf 954858784151732270) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1648378493627121710) (lf 8560181037701221892104) (lf 1648378493627121710) (lf 1648378493627121710))) (node (node (lf 10478164998020038606868) (lf 878297595452440606) (lf 1153040265822011472) (lf 10478164998020038606868)) (node (lf 4228309023) (lf 783712102304301084) (lf 4228309023) (lf 4228309023)) (node (lf 53332287348761) (lf 963870381587415094) (lf 53332287348761) (lf 53332287348761)) (node (lf 7047159865) (lf 8560262104693537964044) (lf 7047159865) (lf 7047159865)))) (node (node (node (lf 13355835527) (lf 3326257) (lf 8560172037099036901396) (lf 13355835527)) (node (lf 57728185999369) (lf 112163272884276) (lf 57728185999369) (lf 57728185999369)) (node (lf 48933166948361) (lf 7896071241543333707806) (lf 48933166948361) (lf 48933166948361)) (node (lf 53332690018385) (lf 1044920335634071572) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 95667109314694) (lf 3408225) (lf 114362497499206) (lf 95667109314694)) (node (lf 4362461225) (lf 1008923970718318659) (lf 4362461225) (lf 4362461225)) (node (lf 8117504253868195217548) (lf 783720896652492844) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7047274535) (lf 7305550239107557474312) (lf 7047274535) (lf 7047274535))) (node (node (lf 118208171532435) (lf 83568118751256) (lf 8560181064089500958776) (lf 118208171532435)) (node (lf 4362543129) (lf 7822320290746845429784) (lf 4362543129) (lf 4362543129)) (node (lf 134705007206597) (lf 7896107279136445759534) (lf 134705007206597) (lf 134705007206597)) (node (lf 15906709713) (lf 7305550241306580729868) (lf 15906709713) (lf 15906709713))) (node (node (lf 855771350710796430) (lf 954852741804097566) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1153027620231151800) (lf 7822284264148849655836) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 119311441764505) (lf 8265096213702441074752) (lf 119311441764505) (lf 119311441764505)) (node (lf 140753999085790) (lf 91268994875406) (lf 140753999085790) (lf 140753999085790))))) (node (node (node (node (lf 1597575) (lf 3514795) (lf 1153022669206519822) (lf 1597575)) (node (lf 125905692565637) (lf 864785697394393132) (lf 125905692565637) (lf 125905692565637)) (node (lf 97926681115943859833552900) (lf 756691602306826270) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 12765570287955020955674) (lf 882790748243132424) (lf 12765570287955020955674) (lf 12765570287955020955674))) (node (node (lf 7379454317793297612932) (lf 3547567) (lf 7231952421693516349462) (lf 7379454317793297612932)) (node (lf 11611234443) (lf 900827140743299136) (lf 11611234443) (lf 11611234443)) (node (lf 119310502109321) (lf 7822194198753371848744) (lf 119310502109321) (lf 119310502109321)) (node (lf 1153045214430691536) (lf 828752501791981604) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 14161207443) (lf 3211631) (lf 130857453863016) (lf 14161207443)) (node (lf 1499191) (lf 8264852997332330070040) (lf 1499191) (lf 1499191)) (node (lf 5436465229) (lf 7822239236948668891180) (lf 5436465229) (lf 5436465229)) (node (lf 15638241481) (lf 134149546344456) (lf 15638241481) (lf 15638241481))) (node (node (lf 10330573011789929414664) (lf 878301993364799516) (lf 8560226106682844512324) (lf 10330573011789929414664)) (node (lf 1548459) (lf 711654508266242076) (lf 1548459) (lf 1548459)) (node (lf 103367511432038939215151126) (lf 954868679756480564) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 958517) (lf 17181016076) (lf 958517) (lf 958517)))) (node (node (node (lf 4630814725) (lf 3408153) (lf 8707836058382994440206) (lf 4630814725)) (node (lf 127005875314855) (lf 1008900880973979692) (lf 127005875314855) (lf 127005875314855)) (node (lf 47833655336967) (lf 8264916051025648255006) (lf 47833655336967) (lf 47833655336967)) (node (lf 6510321693) (lf 936833944040112140) (lf 6510321693) (lf 6510321693))) (node (node (lf 3020136461) (lf 3440973) (lf 101166210285606) (lf 3020136461)) (node (lf 103915460010125) (lf 109964249645128) (lf 103915460010125) (lf 103915460010125)) (node (lf 13758980235) (lf 92364211650600) (lf 13758980235) (lf 13758980235)) (node (lf 1925283) (lf 891820488761327684) (lf 1925283) (lf 1925283))) (node (node (lf 86321931657349) (lf 3375485) (lf 8781397866791225835556) (lf 86321931657349)) (node (lf 135802102669463) (lf 8264916047727113371672) (lf 135802102669463) (lf 135802102669463)) (node (lf 16309199059) (lf 7896125292435443646508) (lf 16309199059) (lf 16309199059)) (node (lf 13429720636300764741676) (lf 7674674271766769500168) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 972878684850667656) (lf 963856087936163868) (lf 8560262136579375169606) (lf 972878684850667656)) (node (lf 4094009373) (lf 7084324429206577840156) (lf 4094009373) (lf 4094009373)) (node (lf 8191327264458147414166) (lf 1008922871206674484) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577781943) (lf 7305793435686459179020) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1543626759) (lf 3195173) (lf 134150351650836) (lf 1543626759)) (node (lf 31338833174537) (lf 954858784151855150) (lf 31338833174537) (lf 31338833174537)) (node (lf 57729259987013) (lf 963857187447668766) (lf 57729259987013) (lf 57729259987013)) (node (lf 6510338127) (lf 972862741193359374) (lf 6510338127) (lf 6510338127))) (node (node (lf 7527046286980775231620) (lf 3473751) (lf 134152767569976) (lf 7527046286980775231620)) (node (lf 96218744414351) (lf 1008918479804039244) (lf 96218744414351) (lf 96218744414351)) (node (lf 114912724082829) (lf 900812289685913640) (lf 114912724082829) (lf 114912724082829)) (node (lf 16443580645) (lf 1108015261108060268) (lf 16443580645) (lf 16443580645))) (node (node (lf 47832447049751) (lf 774702703288090648) (lf 1153040263003439142) (lf 47832447049751)) (node (lf 35737953558553) (lf 1008889885857579032) (lf 35737953558553) (lf 35737953558553)) (node (lf 102762974726248130400518164) (lf 7379517380278345973806) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1958119) (lf 9002947931467330224136) (lf 1958119) (lf 1958119))) (node (node (lf 121506572181645) (lf 107212987334686) (lf 8707908156658962727000) (lf 121506572181645)) (node (lf 12953575583) (lf 864776894657495068) (lf 12953575583) (lf 12953575583)) (node (lf 6510288981) (lf 7527172407557188288576) (lf 6510288981) (lf 6510288981)) (node (lf 1693418338057388088) (lf 1153040261258608652) (lf 1693418338057388088) (lf 1693418338057388088)))) (node (node (node (lf 1122313) (lf 3522869) (lf 8560181044298291658772) (lf 1122313)) (node (lf 101716168335497) (lf 116553870237748) (lf 101716168335497) (lf 101716168335497)) (node (lf 57729796874249) (lf 7896107270340352737310) (lf 57729796874249) (lf 57729796874249)) (node (lf 1585320401457348696) (lf 13154607172) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 1006739465) (lf 3514795) (lf 130855172161606) (lf 1006739465)) (node (lf 532525) (lf 6420169582758764707864) (lf 532525) (lf 532525)) (node (lf 8707854109071898083468) (lf 783720898397323308) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 6912794663) (lf 1152999579059339272) (lf 6912794663) (lf 6912794663))) (node (node (lf 6715326495144419672198) (lf 963853888912908312) (lf 8560226100085774745656) (lf 6715326495144419672198)) (node (lf 101717107875993) (lf 7896125281440327368728) (lf 101717107875993) (lf 101717107875993)) (node (lf 8117540287063797563540) (lf 7896125293534955274286) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 130857723298000) (lf 1152999579327774732) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 8191210140077751713934) (lf 1008913529518686238) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 140750441906360) (lf 900805692616146972) (lf 140750441906360) (lf 140750441906360)) (node (lf 123709622493385) (lf 8265060189303468556360) (lf 123709622493385) (lf 123709622493385)) (node (lf 135255903944894) (lf 114358739402766) (lf 135255903944894) (lf 135255903944894))))) (node (node (node (node (lf 1335443) (lf 3211529) (lf 8560172033800502018062) (lf 1335443)) (node (lf 1026913085091496068) (lf 900814488306475052) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 117111478853765) (lf 7822176178857304195102) (lf 117111478853765) (lf 117111478853765)) (node (lf 1810587) (lf 1044920334828765192) (lf 1810587) (lf 1810587))) (node (node (lf 1006739467) (lf 3293509) (lf 1153055655092715542) (lf 1006739467)) (node (lf 15771984011) (lf 105564055650368) (lf 15771984011) (lf 15771984011)) (node (lf 128107668906121) (lf 6715398561528040243240) (lf 128107668906121) (lf 128107668906121)) (node (lf 942147) (lf 1044925283906158628) (lf 942147) (lf 942147))) (node (node (lf 15944596496403) (lf 3342703) (lf 134156257230956) (lf 15944596496403)) (node (lf 65424633159703) (lf 7084306412609045069848) (lf 65424633159703) (lf 65424633159703)) (node (lf 5436448841) (lf 7527136367765052981292) (lf 5436448841) (lf 5436448841)) (node (lf 7449976939) (lf 6789140484234552836104) (lf 7449976939) (lf 7449976939))) (node (node (lf 84122774184073) (lf 900809546141335580) (lf 8707836088069808390212) (lf 84122774184073)) (node (lf 1564827) (lf 6346436651858344083484) (lf 1564827) (lf 1564827)) (node (lf 119311441748167) (lf 109956397858868) (lf 119311441748167) (lf 119311441748167)) (node (lf 16443654372) (lf 9002749775282748817420) (lf 16443654372) (lf 16443654372)))) (node (node (node (lf 13221568645) (lf 3375389) (lf 1153052356020912142) (lf 13221568645)) (node (lf 8486322024707362447522) (lf 819750800632234030) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 98531217821732469624815622) (lf 7379481342685233922078) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 761933) (lf 1071941932861472780) (lf 761933) (lf 761933))) (node (node (lf 42334217805837) (lf 3408207) (lf 127554489745446) (lf 42334217805837)) (node (lf 1062952877763674276) (lf 963880284506996808) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 59928551710789) (lf 7084369471799921393704) (lf 59928551710789) (lf 59928551710789)) (node (lf 1876069) (lf 1062957274601717828) (lf 1876069) (lf 1876069))) (node (node (lf 702645114753925252) (lf 3473789) (lf 8707691955289546227748) (lf 702645114753925252)) (node (lf 135801968320663) (lf 7379481339386699038744) (lf 135801968320663) (lf 135801968320663)) (node (lf 16309182611) (lf 1008900880974069804) (lf 16309182611) (lf 16309182611)) (node (lf 15906676909) (lf 1153022668803866632) (lf 15906676909) (lf 15906676909))) (node (node (lf 253979) (lf 1008913529384468508) (lf 9003056051943247773766) (lf 253979)) (node (lf 12953559197) (lf 7822194192156302082076) (lf 12953559197) (lf 12953559197)) (node (lf 9076798001593970114710) (lf 864791189248278582) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986913369) (lf 9002893890470824935436) (lf 7986913369) (lf 7986913369)))) (node (node (node (lf 4764917767) (lf 3326245) (lf 7231952420594004721684) (lf 4764917767)) (node (lf 2751766537) (lf 105557411659811) (lf 2751766537) (lf 2751766537)) (node (lf 44535120453641) (lf 819741998834958366) (lf 44535120453641) (lf 44535120453641)) (node (lf 6375989279) (lf 1098956382188822542) (lf 6375989279) (lf 6375989279))) (node (node (lf 3154370575) (lf 3359067) (lf 114362363281476) (lf 3154370575)) (node (lf 131403384938639) (lf 117653516173379) (lf 131403384938639) (lf 131403384938639)) (node (lf 130306155323589) (lf 918826688195428392) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906676933) (lf 7231754255613330292744) (lf 15906676933) (lf 15906676933))) (node (node (lf 118207768879251) (lf 819744752580083736) (lf 7674728341350577111096) (lf 118207768879251)) (node (lf 3825655833) (lf 8264961083723387158552) (lf 3825655833) (lf 3825655833)) (node (lf 134704470319301) (lf 8264961095818015064110) (lf 134704470319301) (lf 134704470319301)) (node (lf 16040911023) (lf 9002983960264349253640) (lf 16040911023) (lf 16040911023))) (node (node (lf 990895282651873420) (lf 878307491057238046) (lf 1153051261475323992) (lf 990895282651873420)) (node (lf 1564855) (lf 954848888547082268) (lf 1564855) (lf 1564855)) (node (lf 5973385241) (lf 8265042170506912530496) (lf 5973385241) (lf 5973385241)) (node (lf 208914994659388) (lf 82472901722126) (lf 208914994659388) (lf 208914994659388)))) (node (node (node (lf 4899282953) (lf 3473719) (lf 1153055654958497812) (lf 4899282953)) (node (lf 128105521160357) (lf 123156241842228) (lf 128105521160357) (lf 128105521160357)) (node (lf 119310502125765) (lf 8265060166213724373022) (lf 119310502125765) (lf 119310502125765)) (node (lf 123710025179345) (lf 14496235547) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 5435940873) (lf 3228003) (lf 118761215164496) (lf 5435940873)) (node (lf 3691421747) (lf 702645109988229144) (lf 3691421747) (lf 3691421747)) (node (lf 61028197556295) (lf 819749693805723692) (lf 61028197556295) (lf 61028197556295)) (node (lf 15638257831) (lf 1153002877594271752) (lf 15638257831) (lf 15638257831))) (node (node (lf 7896026205551489900678) (lf 711654507528044572) (lf 8560262128882793775160) (lf 7896026205551489900678)) (node (lf 105565532897432) (lf 1008889885857792024) (lf 105565532897432) (lf 105565532897432)) (node (lf 9003002018649834291348) (lf 1008901980485697582) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1990771) (lf 1153003977374351372) (lf 1990771) (lf 1990771))) (node (node (lf 1351843) (lf 92369915904040) (lf 1351843) (lf 1351843)) (node (lf 680003) (lf 918820091125661724) (lf 680003) (lf 680003)) (node (lf 1008925627905638600) (lf 954875276826361932) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 17248821441) (lf 130851414065166) (lf 17248821441) (lf 17248821441)))))))
set_option maxRecDepth 524288 in
private def p38755 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8aa223c403088d20ce0ac8867123620ca9aec283093e02629adc06f08954d6632293578cc21a3a935c07524d54d560b286690b714d4e09c864d0af14d462d38446a69f0ebc1dc8d00832b0f7c3f9417f82fe41240c890ce82ff063c0ca905082f705fc009817aa69b44b485a831120b54d2e77c8f1706223c129a4c37106da2d2a0c6c18d20a2433c0c2908c831b4d24824818d20854d260c9818721094d1e087813e8f4f19142fb868e8f431e9c35387a0a68b0064061920ea6871b9c11053418ac218b299fc0a3019d4cf63c1879e86631e0c371879e865b0cc419683a4848b0f741f08244a677198c347533987b60d02485c7f90d290ac6445890a841b07ec01782b104194cde3908742a66b028c0775333814603aa998c0a301a54cbe3fd83f2a453070c914862ca65b04d4992532b84024ca63848244a64f0f5493e4697877a0f641f946958d2e186434a487d925a21f2992c64d23e5077e0e081dea647199434753218146034298fc1c7038203423c6c5370f194c7605180eca637080c14b8022a6330de409f53178dee10f61fd843ca3074c5c3e587c923054c5e8c387cf23c54c561fd8061087d4c4e10087050d794c4608b85a10a814c3e13b870500ce090242bc857261b24d440f486d924621b2985c5590c594c263888229260f03cc4815305820e3e4a981c013003203b2980c7970f2a32e297fc54f127a232e49688caa5fb100424b92fb807e10ba97cc6bd0f1218b249cc35f06de36ea408c93910224bde4778676a5eb0eb41f4492b927a1f4c409c81312554bce1d787dca17f18d43ed441387f2104a856c855114724cc45150a1a14242fc12490aca143098412a90a0a5e307ec10652ef80ca024a976c3f90d8a11a420947858f0a18b2975c30b0d8e00cc10752e9a5d2041c07c8ff6a5d33d9c0808f8aa5cf043c0a052e587ca07ca971c4af0c661332970c1650cd207da06cc66b07ca1fd206ac0d500120362904c3dd24114b7e325841909dd4b7633387b90fe54b6e3f8833505d14b660df83cf029e07a296bc1bf07a203940f552d587721cd43f052d391ea23dc44941f3838607ca968c6630ffa4b3e1ec87f4a59b19740df815103ce4b2e2cb83f7a4c6213a0a4c1bd0cee152c0e741438286002c0a443f583fe00f4372827d043d026e1fb839307e9026604d800701314b26024842a900f14f401080130b7216dc383844a900b00144038804a58f1c9c25d52c5814e135c069444f80e6113a41cc92d1071113e20185b30e0e113a961c3e30fed4b0636c8428a57f0804199827904854af6363820ca54f100c953456f87be1fc22afc55f0ade18b28e9c3030749473632584f2a2eb47348ba91770f8645ea8e6d1cd238a1f1c8e951cd8f9e1f148e652bb88fa4a9295cc40103fe012c01152b78a6a18b2416c93510594ad648189159266245272ece5d0c594ace9578904a5631b9c025842c913f23ac44f52af926a215a956c7830f754aae24392a98dfa4a92953c5a9090a113242fc0470289203e407885e815b071c0565265815603b2425d265109511262018448a54b100c22552a38e064a8638582e2a523100c948529f8422008a40cc8530cf2206447c529d8cb2197c69f5281a502212a94dc74505cd4a662839297902a214294ac2450e0a4a4e38487f6a5231c2c225528f8e12090a946c20104894a2e08a8176a513043c0bb52878a4a1a3a423c649108d4a161e081dca507195c31b85070cf222f645e9281928a23b293fc13d026a008a09dc1330276008a93ec29505cd077632681dca4f7192c2bb52798806113a93bd2670cf149860e09260a4eb08043858244a4e70efc1f9525f8382497a938c94511792276097889d105f246c417490f9246243a937c7830f3921de40c8876a4db24d444d526b8e16090a934c8ed11a3251446848c3908223ba40ac8151185499e90188eea4cb251449b48d991ee2362931c81311a94986327925f877e077a92ec89f11d6217292dc3bd2475237644d893511b947ee32791faa4b321d44968842a4af05940db5255913624d448252538386071c07652518f2e0ed43ef524f90ea24b449e524d852a0b8a925d24b0f921f2c867524ba1a21f348865249a1ae443c3e79118a48f205c4a05245815e1cac91d5243a40648ca920c3bd07d948ce1d99232a47f0de41f6523d840608141d2523b852a0b0a91cc39705c548de3df87bd221948d60318095001203b240dc81b10f20c92919c6430f2e1f7a918c3c7241948be90983e8a45b223c420c93b108148ae3d487450fed48a608b81f2a44f223c439c93b10e5489620284070c59488e17f8314a443171c2988552a43f14c42cb521d86ba433a90dc11d0f1e15e290cc1bd0c86073a90bc11d0331485619b87f6a427480c4475211903623442cb520f828a076a906c2ff0649482e32187dea413070c0b181f291f71b8c217486190aa03ce499886081e303c400880f2912b206444a4803900623ec350416786ee020c0b381b6a40f043c01141f5838607d2902c5350af1480e49d8938a403018c07651ff911a47f64a2884aa3f7070406688478782077a40bc817108d47e6420893b105147de32b867883bb070409c81dca3eb1ad435681c303e605940b187baa3e707040ee51f1837a18dc1d681ce8cfb06fc32c83cb03d119ee33e860b0cf547be39483a30c59) (ReplayFast.packedGroup 6 0x4ff60ed864f08554fee2b988faa7f301a422453f780d2483a9fac4b701594fce48293d2a7df49549e95307a60e4f4a9f2c88d07d14f869e986c5006a2414936841496e317342f28b70a7ab1bb421e53b380b20b3c3778228a7334c5c9c2d37927154da626392ec915322a498b53098dbe10b2971d3f30dee0b3c45452db8cca07d295ec7fd01354a5632481da915322a44358228a49709ac1289134a4931c141204005905e0012918c70b0899483e37e844c82b3061c0ac41498c6e05224a2d22527a924ee1ef92da92670704907492d8dde4c22492c6c127c90c7e030831e9243080494a491ba4964922480c40127dd23fe03893e091ef014c9c248f588024da2475c061276523a60fd92bc91cf145497141cf837a073a0f2c1bf03c907ae0df81ea841707ec105420f83f6083a0e8c1bd03a1074e0de81d2839706f40e541cd837a0732207c3f9081d10461fc8410882f0fe420b422d869e48c20f6c1bf03d907a60df81e883cf06fc0f341fd83fa08b221fc3fb087d08a60fe8228844f07f4113444187f6110244bc46d2731220e44b888290a7225c4294849912e212241ec8971079221e47b8886917723dc47a488b91ee22ea41dc8f710752036445880c90df222c437480b91d6202a453c8eb114d028649080a09173248445c48af924222ba415c921105521d64968874904b24ec41248099276202245ac93b116922264a2888890f3251443c48e592362492400c93310011a8648086a091c723fc350461791d2185a470c8e30c2d237e47286169113237c30b488791ce185a412c8e10c2d0e4644483909013221c1c840a1904a0282002c8090009200640080049017202c002480d901a00129f9c6f700c213f421e53ab83824eaa9dac05b27694fc63249322a6b317ac9ac535d83624d729c5c06127150d262018348a6b7100c9ad4245840209129a1c1ff26850836366820ca623101c988531780c24c5a970c1c325c14b1e20292c6a5af197c96b52eb84ca4baa964c401259149061ea9240a583100496052a780e64a9a423c1c1108d046e0e2811a8543080c15042418402090211fc201047d12ee20284ba83b307040ec41db8382076a0f0c1c103c108860ff8220843f07fc10f421b83fe086a10ec1ff043908f6100823c885710042154431880210c2226c40308990c1e10283068a83101c2a0421983fe08620f8c1c303e107de0e181f683df070c0f7520b8776482a216c401085910a62008428a51f01c494753c58e0e4f1295fc071257d4b761ef92dca4eb01d493a52b188024ac29f7c4e108594fb61d0839d06850b160ad802285830b041cb82c4a7d7120c95253e980d249e29b3c46d26cd4e6601a9366a6130954984530f80d24a4638192a485bb01a494842d98dbe4e62121c27700ce0804987870505b20b7412153e1821e4f829f3c06704ee208a435c88b10d54f961358710a74309649d053e38c3616d29f0c33f02f90cae25b84f28487090c19583a4a61307f41689308a7bf4c1c38848d58c2e23542cb53dd81224f6e00480eea51f080419f928ea7b3080419a8709047d4d1632793449047080441153518e0e4d42464c93b11914d9e1fc86c526cd4f3e1fd93cea7af1c2419a92aca7ab1e1431681170a814d06089862c8ae315c49a0441587f21052115c1fd04554e860fe86ef27414f4e3628710a65301c4100833f26514f46013819101014f3e2c3843ea6eb07f49ba53cd8c2e235646a892d11c54f2e053862ca79301bc93c53c78d8a4e3e375871090471c249c742b18562208a9dfc1ab277d16b62d885ac8abb157431653c5880601cc2d9844ca787192c2bc49358dfa112e20180690895248e38f874c921b24d4486491992462462419c2af0d96132c9cf431f863e1644419938aa78306b49dfc03b012d247e3a6886b1116247a24ac6d909294ef63fc93bb8cc61a4a24ac56b092922164a2888507214ee61ec932ea70b07f41299384a76f21ac445891f0e954ed6379850308794ece18c938aa76306b49d7c03b01254eb620186fd091a112a935c20124d515fe0cf80968af715ec30d857e885f100421753ab8c9a076a9d4c7fb01354e9e1cb82e0a74b0f4c1a0839507d94e8e37f827b272712649c94159806a1524086841502b22264418c93310614e8618c822aa73310040229398a73f1c7c39b539d821a05629cdc2c701dd4de69bc88a6a73313a4216478789ce136431645ad8b5a18b219ec78707490ce619c833d074923f649a88fd0d414e5e1008242a72b1bf424093938db21c729c8c3e307494e3e19a8242a71b0fe40158414892b100424a530d9082213244dd30d11354dc60159370892b012424a538b83fa1bdc11552bf8dfe4afa9c4c767270f0f9433587f2892b12542175385859e08a29c1c2c701e94e064818710a6ff0f949bec66b03e54dee93688a4a6f323ac43445a58c4613b22d0c5a50b4218b29bbc8a312054dd61688228a6e71ad43ce537187f21b3c2a38414a5f71c6c25445bd8806120c97d45bb8b7618842de536f80ea4a429b6c5ef26d714d42dc53698f061b8c35e53678a92105297ec6e30ad24bf247dc40111f5219e18f8866904323ac410439b834e019404b43498e0e01a42264347868e0e6c1a4536580724cc29b1c6d70e394bae0fd92ea90cf07f443353618016001c0bb535f800e05e2433c6ef00ba)) (q (ReplayFast.packedGroup 6 0x56ce1178346ab631fe4ad3c75b2b4d56be3fc8690ab5b19249de55918f725642ad5c1390aed4fb611793ed05c556a60b481b685bb0d1c16e85baab4f0f8c3fa55a5a40653e2a6fc29129bd568e08e9294ab430384a9f559f8cc217cc347559d85fe54faacdc3d505c508fe384823eab3302bc0ec55978c6a4942acac3790135046e098853d023555161bc93a8a47f0f5491f43f18c920efc8f983d90ffa198caa283f0ab2701b411e5565aaca24f2ac8c16b0689563e3318690ab1b199c967558b822656263c48540ab0f0ccc0389288ab0b24ac9055583877e4ee29ddc7fd27755606072953ea537036c94d557f901221ec190557da49e0c4aabdc0e3202d55e62948647277955de3fd87f2a9c31914a705325877e4c92abac22f05c555ce31885d70ce555c61ea83f2aadf177c3e9556d8e6a18fc3f1556b8c7e4b52ab4c4af099d559e2e387950fa555964658552aac71ecc3db95618e7e1cec35e555f8f1e482a392c3d30e4955764a194f8aab71c343ba555987b20fb2aabc62309e5555636f842eaaa7221c4a0555190ee233aaa7c2ff2a9b1e6ca93554b8c761f4ca6e87deaa9315e431384f2aa8f192442391f3008203040988022aa8b06bc348554385fe549aaa0c2230645549e1da9526aa7f0f3c32e81570f5a07b4192953d90fa213aa9dc5f30d2954e6371842caa6f1c1411f55358cc65392a99c75b07c60b8c03682e6aa6314e408d552f9092233aa96d2030fbd54ae15e95298dc2087aa93c31510ea24f43ef55258ff6548e1de83f2aa430eec321872b0fc1547e29a85b6aa3b49445ec551b823a47caa8cc6610be61a42a8bc4af0a1554560368022aa271e543cb8da0aa230ef4a7e550f877a4ee2a86c941117619ca85fd203217d536613e94d8aa1718ec9285509a52e142aa83c665241154162e6867aaa071c1c2235501824a073aa7fd20324a1074e05781d2a9fb0f643fe83f2a9f718ec3ca87dea9f31e5490554f787b20fc2a7ac8cb0a9d53ce2ad862ca9e310d42cd54ef8c925032a76c153064953ae17f8884a9c31984a7054dba9b61332a74c12d03a5539e2fc94e58c8a1a42a71d4db03a553862f58690a9bf088c17154dd902624f2a6dc8b91089536601e8096a9af1c1c225488b91162502a6ac6e50435534e49e88130fb1534625d862ca99f24fc45c84ce906f210441b54cd808e0862a65c22f05c1532640a8506a98f192492f54c58c92077aa42c07308914fde1e9837507e10e464158850863b1b4ca42431b84ba5212154c2a5091a05ac04b42a5891a4fda0aac041028e07040eb862c814307ec1fd881f103a4abc07988a325e24e2c21e843f05520a9418e831b02aa0e4440284b30141481e0359206a9871bdc11454c182220c1aa20c06d288152fe37794bd8d8e1c42a5dc6630fe552e603792909137009c9e8889b26cd50762a6941ca96f1b9c2478900a49301b492445a38dce168a3a8c0470ea1511e3699446a96b19a40fa54b38dce012c10f54b1808e51f2a57c8d30b2552b6022842aa9571b1ca4254a9814e4b1aa53c02b010152963768710a9471b1c375945129094e3e363938ea94316a423f92308b47012c217459f8b46167c316482f905e083aa4fc47d120152663629498a93b15ac964549b8db2124448053fb80924fea480c0451201526620a84130c7214c4a4bc4cf1172237aa4ac27528bd4dd637a93748ea309fca2f474f8e9e1a6c3a8549380e64aa2a48c6d30825121e37e8486a91f12d4394482f905e04baa31c54928c5523636d871c890f121c9ad548b8e160902a44c45d0e214bbe0d392eea89f513c209548780c6028ca215485805e0aac9785483806a0c2c107439b893e00f4140839aa903017418c822aa8ff16a49fc547d8dca087aa3dc6190b7151e603281a5012d51de140803d28bd51d694892a90eed51ce38593eaa8e31884347546f806e1b4ca35830b28db2284407820ea8d7152420a544fa4da513aa34c26108da518aa33c2b7043151963779448a8c71b4c978925d08295186a2888e8a8bf1b6c10f545d8dce087aa2dc39d0585516601f84930129515e373821ca8ab01940d28090a8a71b1ca28d2af289f2414388544d80d2123404a485b80d24eb2417c82f10b5512e01f8499012933161a6834706323312a24c0370d8e1c44482926d255e104c97884bd05464d92a23c037082a150c0a253078dde4c1a27bc6ef04b608a2278c4f10c3a13daa0fc0f328864e2c00c941ea88b1bdc03082d109f622a2208c0350821510e37b806101e64e6c114544185be4fbe382928ca4930b7c9244567a7de4da229fc53f0f16046a2aec5670ab94f3e02f93ce8e4b0dd41f642b5856a1c94a1a543f8cee50f641288eea8770c0c3c65439853a1af29bdd37b276950de2b98430a86b0294150543384a223aaa18c3d707e550be26292ec8823152420853a180ba4e82a16c3c103c150ae01c8090a853222441f54278e0649e2a12c6450aed4b8e02c92e2a60f4c1c9d9542387ca508633581f4a83f0c5c0be536980624da2a0ec6cf0829506e0a9843ea8330b3c114541787260d2aa0ac03f28271b6421654118c461a4aa07c6fb0e3950361df91f2a8170f5c0f7540986324e62a03c27b00ce0252925d24b227a095489850a78c9e076a852d0a708a64292a02d37b087d500e2bb94018c4e13ba9ffc66b03e1) (q (ReplayFast.packedGroup 6 0x38947138581062e01440c1939c930b0e641d182c3038e070c7588c8a898338ac30f862b017e00fc27a839907460b0c2488e871d42071c0e184c1130a083442c890f106603e40758e50930b00fc0e381c31d32132c67a82d301d63932260c03f048e130474c84cb19ea0b444c28e948983091c01f8261049213042658ebd04823a92260c2f119e912462488e8684831bfc12044918c3e18ac0e381c5257213d405f803d07320e8c16184912c22071c0e182af0982132c67a898501ea3aba4c2c625073e4a4c1204491808e00f40e381c525720094b0884910983040c70b4491855e070426586cb106633d45dd8d0512220b4444f8413082e04b47338e1104ea11c4737448181fa388a05fc39907460b0c31581c5073e187c0e38481098207fc10392b90922008c27a8403130a02fc15796191c7e38cc71a8e2f2c2e0b8c1688e3b05021c6c7078459149102fe30f862b09ea0e8c0e0839f1c7a3b5451282e31d5a0b4452780bf131528961398e20930b3a141cc83a30586187c31581c7038a130495c84f503fe008c1038481073e58641718e60898312041cc83a3058607141cf81c709823a845128e5b05c608040118401130a3afc760960f1c761dcc7224ec18802132c73b49859d4207044c280b91c79396e75081c7038658547308ed505a603ac72d4e61ac2a071c0e180f5038a071c7578201004610047304eb185a603d47114ea19d42584c71e44c189020e641d182c30c5607141cf861f038e13d4200802304020b8c7588eaf2c2a3a842608e3c9d430aac1578ea09d5f3b0416982cf1d5d3b0631586250c3e18a472782d11cb93ac60e381c301e913067178e231c5a0b3c1569614892307140e384c0890312041cc83a305863ac40e281c709220ab41578e2d03fe3b040114ec98e361292760c2af038e07141568e2d2572187c31584f51c5e0e8c1cf925305c2388c1678735149d130610e81ff0d52008a248c39907460b0c75884810922187c31584f524a61302513c3cb07d128960e281c7144a289c0114ebf9d7e13242628e329d7f38dc2658eb889830e8c0e2839f038e070c17096151cc2008c51489c509822892730c1c3145a289c4e484c181ca39442658e2289230e641d182c31d6218ac0e281c10c3e071c20092b9004628a44c184c1092213cc5128517017238da248c49109260a244fc8e6104c2095474a4e619d3e092475544c187320e8c16181c7038a100401186ab0c56187c21684f3038e0714200802303862714514839f24a657e4b0a876b01ca3982240c39907460b0c758862b038a187c0e38e3d1d5a130401181ff0d561acc75082ab049227e47698ebf09023b2476b842d09e63b0443192af2956587a76bc1ff1c7a0e641d182c30c56187c76b8a2509e6124424982889daf070405c898289034a94241848105113b4e1cc83a3058607fc7508e3d055607044c1862b0c3e102427a80b914493b060e381c30dee018476044c187320e8c1618eb11d5a38f43a281c7038610042018ebf1d9200c437b806109823a8415586d304924bc476b885489831aa410e84c11da60a04710c1031c413b5e0798ec1a8323b02260c2471d5a100c76480610dee100475f8031074606ec0e0839f08ae1b1476b889f114e10542099369087a10fc31c84c10a62196c41288bf0a16036c16782e1131602fc5074ed780c21bdc0e381c310d24ecc760c2292706396a758c62b038a187c0e382010046100435484f51d8238f4b0d8ea1043a09c413a8eb11da61f1476c87e51dad586e0e082ab2c35587e3b48ed29d83187c315840109ea100cb0c82ad0d9a289c7608e331c6a00dcb0f8e3b0dda115cb10c26128c1587e30f862b080213d41568a271d8238cc26287691c6d3b0620084cb09923b0475c561d8ed23af2760c4010ed63b02b0cc6a9080610040e09619055e586e51380b9130958660e281c11c6638d471686cb043a091c138827304ea38c47078e3b005611c402a86ed0e222414484926d1042105404085430302063c0a08e24ac1f0e641d182c31c7a07140e38e3f2c2e0804b078023048e0984354821d1c59585e71f8e3d0d820e641d182c3038a0e7c0e38e2f05c60b44b0a82ad1c5a07fc95c80231c66100c71a806108ae24b2b0ac1c5038e283c5068022ac1f1bac36081c5038e08040118401080638cc71a84570e22240c451960eac270ab47165611807a383c0e381c301fa03b4711560f880638d422b93b524a6388ab06c15103cd582e118823324f1582605f81d0ac0f08bc1bb828cac0b1ce439e86bcac07101c20185b6ac0318d491787e0abff0f1c19083e92bfb21f444855fb8e4e18b2afcc20304020b82afbc64d015618b2afac6372a0157ce0b78173004557c629a85ed0aed57be200840509d957b63199568abd70f74334817503e557a625584a30dfa49e2af3c6372b8d5796334816503e1578e28395e1902a235aaefc66902ca07caaeec6372b8e230c33b55db8a3a195caecc6372b8e575e4618678abab038428e81eb2ba74a0433d55d183c24fec27855cf8c4e188c2dc55cd83d6572e9408676ab9317bcad555c7876e02dc0e855c5a32e3d5422c91b0ab87114c2358f34ab8308bc17255bf846a0d1aadec723097556eea54862cab7318fca67956cab6f1b9411042e98cce1fca172c2e9073a0b92adac13927554b56319950d25a9) (ReplayFast.packedGroup 6 0x1204012802b00523abc72480d71c463ac2240c1091c5612044c5862b1c5606ec08484811316100c2608e67008a38d2260ce2b03760424240898b1d0a07140e38e352572388c8548ecf1d521b1c2604e35a4a638c607e8e509c471b7ca4f498b9d0a3abc003931e890304240dd8e2b1d0a1204003806f1d2a3932240c109090218ae74f92531c99120624086c50c55249674a8e848c57494c07e8e4f0c561306029892c890304240dd84031c5601d4733804101fa388c24084031cce010c38580750d8a249407e862b1c6a1bac482890927c24abc4108549098202049298e308903100c7338043008201d44c58e470902393607e8e548903249474281c109ca120406a82a301fa3934a318e569c8f03f47234e35a78e18aa718c04f1c623952315c62b0c4a187c3148e3489831304107c129041d392674c86e1130b0aec11041bb9c5601dc74281bb130a00940158029004e39242888e5309d239da729c1c1038e035c15d8e991cca1b7c16c84310ad612a2724ce850382071c75780d7057642a474c8e650dbe10c452485731d463a724c2c9251d0a07040e389850212034474a80cf1c920a8c15d88a11cba42a2724c4bd1d563aba4c2ce85124a001c0208e491ce212f44c2926d1d5604247574e498086010400389250546261495788e91ce526164c281c50386207c452808101fa060473d86ed087e160492981791c8e060c7244985838e070c02a8053009e3a9c4c28e529ce3070406a4e5d901e23a20ddce2b1d0a18ac312861f0c5203f40848e71037639747678ead1d2906ee37689251d0a07040dd8eaf263e0354012804500860a8c74c86c728c106ee3768055015e24940dd802b278e2414481926d114610f421f850109fe5262738c9251d0a07047658ec309ca3a5473880d5004a010c75b82a31d364f1c95988e89d630aec8544eaf89ca13a475c4ead800e494a755c6c5082523de37b88f69d3f1d947424e598f7216fa492ce85048e20c47558e9f043a02fc492806d1cb13a7e136825f1d3d3aae7438e129cb320c413680fd1cb10876021821c9d471f247514ea58f720d2a750c16b03693a5e0cf8090843b1b8415d821c9d2b139498f4e879d0e00e47154e878382071c715931f0e82033a417c6d1062220ba738c04509c24c7a737c3a3073207040e380d101aa010c15f4e6d88b210f2735c041019d39a601c80949ccf07140e3820100ea008a730c6c104b61c4272dc64307761f82721d2d71c8347fc1f44e3f80ea522a71ec6430fc10e7e1cf86250fe92496129826d1d550ac61588924800b00140974e2b817e38ac07c81031c96018c709431d806e1b4c71e831c9c6f38fc71b845708da3b1271fceb71d7a118475d4e379c7e3b1a05fc0bf1c6e1dc47494a258dbe00fc2498a249c1f383c73b4e3f88aa3b4271ed25d082538eea298e249c73120ca5c4e379cfa041c7154e35a4a6397237dc6fb0fed38ce43093749c5f011cadb4e1988a24a4470c847908e211947174e199c32115c70b4e1b9c3611c423b8eb89c37386c2348e1681eb0e8c1cf81c7038603d4950935a9c63013c0288e57254e3922717cebb09023ada716c333051d389e030892c9c4b0984a554e2180924d1a70ac055087d38462008403094d292636f848f144b137c216456788d2159a418c625073e1db43b087f490072ee405c8d28817f02fc7424481890a4a4205fc0bf07320e8c161862b0c3e18a42408a2510622924708803f007613d42bb8e211c4e200c75d8e25093a122475e8e151d6d389e15784cb1a6a389c07c8e23a4a6391a710c6290c3e00fc01d85770c5613d441882af1c46132c69a8e271cda38849488e689c4f15247404e23807e200c75d8e231c4b041c75c4e23a5223adcb0e8e158d9a098437684611c293886315861f0812115427a8d289c2b51441064e11944a384a524c39907460b0c05f8481144a29247094a4f90c20832524c831007e39dc30f862b007e13d401d82af0996292452781071cd5293e265861f0c5613d424d92911a5239a422b87691cdd2926527849b252234a45248e0f9cf6115c7414a4f820e39f2524c03f0076293c37c8a4926c5293e0e08bbb0c3e18a42be8d05025a34d2524c1c11776022459881251a0920c6012862b0c3e383c01f803d007613d47198ea11c5a38945248e3b0df220c43b48ebf149e127c9b1808905062cc471883691a09293e7128e330c3e18a471c85770a9234d2418ce251c5a38cc30f86291c8215f44184a498d960984474885d255e227c482942f26ce38dc71c849b252238d422b94a4944b040c715498b838e070c4c2c2df01e92476488889f082520c62a683111a11200e401804b007e3852401ce17007a3a62240c3a3073e120492982e68eff229c48e44c1838a070c0c0818f03063a5c738833302ed124632c95cc8903120407c81c7038603d4725448189820e641d182c3017e12447438ea10c3e1894315862923de00947168e0f0d9a097c978885501e626142408e2f00a64dd2240c71f1c5a1b34012825f25e221644878737255e241442a883103f60034007898b1c761bfc13c928d144a38cc75f83f90902200c3bf87190d7912063798e35090e1202512ce311c5a07ec006800f00921b6471286bd06161dfc50988030de21ecc721498b8dd61c44228847108ca11e47198e351c720124a50923124ea)))) (q (q (ReplayFast.packedGroup 6 0x248633583e512415a461d787dead1f1ee43fb568d874a19acb24568b82ca06d2a47c739291d1d7e3af92c2ad131d041605687a61a399ab42d30d2b0d5a0e1f1875f05c65a063849568acff03847b3567d8ea60a82b3dc3ad1ccd59e63a287a92ad159de031806b036559d60d481f2ace70f2cac356718c36189c27a566f8eb60362b36c7e1248e39c2aabc6192aad0b160b082c4acd7018c04a562b819a58aab34d665086a18542ce566782b654c2b32c51b086a141ab31c1b9036a019404a53538bde14d49a9566187a207aab2fc6430776595c0e7563781d258dab2ec7b90689552e3ca85df2a95222eab5888b2995596eb168d26a917037c1e8948aacb301b40775657a48e482ab2ac0db27fd594e3c787deaca31064af8564f83ea028caf6564d8cd64822b25c105033559260fa80a92bd9591e07793feac8b041c866564387960dbc7208ea6aa031c6ca805641883213c2a65c63f0e6a532ab1fd2b50e9558f61e483cb189158eeaf981f2a84312dcaf64921924201b4a10543982a606621d1c3a1072e0e8ca1c5639970a055c58b563781ce008ab1ac1f3245205f2b19cb5f1baa054463256318c7e190c60254638c961064a318574ac5f349c1768d6aaadf1e54ab7562d85ea334ab15c64f03c158a605580a309dd551e3db9546ac4f08c407482e4ac4b0b8cb0b82e6ac470f8c3db87b3287158568f9961503bd50e691e94390749587e1e583c718c95876179961b85ee33f290ad21503e5583e1e4960eac3301b4411561780da4e5ab0ac04101a5584e17c82f7193558466b582f119a5583e1e38d5eac1b0f8c93e560982ae0792b00c6a70d461eeaafbc90f10b157b60f981f500d603baaf1c4af01c6145c32d850aabab00640be55d185f20bcc65655c980c64ffaadbc79d22594fa625593e9094156ae033823cab23106427642a181520a82ac3c0e10cbe07aaab6c4190bf615eaab4c66b07ca1fdaaa3c7b30d79545638d828a9d8f19347635501845e023c14654cb8176530e28b9568a9571f84a52c3c7245d528e44a83e8a943482c08e878f0af552463ad9490a93317ecad554918e361ddaa45c65d03d552268fe83cb03d5520e4208e66a8db0f0406682c2a8d7053c0f2475d8eba523aa34c14b0335519e0ab865d03d1518e31384eca8c3190cae354578eaa1dd23c9c79311f9514e14a82be8eab1d543ac86bca88f193cae84ed99dae3b62751c3d51d450ca622b83289cc31bbc7305437838257daa0ec3af2c01506632b95d4913711b444d5415806e51a29a2c6ed29114c1e23493069d3b00249a24e518caa3a7203ac0751ca139b602a8e6ca80b0f7cac853df8a6a57229d9c5152bd94e7632e960ca7070ecca80537184c2528a9b4c03528d52dc62f08b70a6cf0164a0c4ed5876e3b52738c3bb1ce139360348e4ca6a300dca48534380c2530a929c06324a54ce62379370a59f00d4a0e52cb8342561a95cc3b92ad94ace0219466a54f09549d952a188064d42949c3d725b5248e28186f305a6248a8c1d1830f7a1f143e19180a4bb0efc0ee49858dc22612723c6e31c8d48e60259456a4631264a0a521f80ea48c28f7c04b26853b6633580d9270e482438087ba9daf0f5caef4ed58c825822769c6650bf21a42767c6370766179433b88c32be93b2e95882d905793b1e8f981df014649fa762c13d03c13b0e31d81270776073a760c22f2671065633181949d73191c294868c9ccf19047334eb78782551a758c2330eb24932757c7fb259d3ab632a86370ced3aa696581e8800b027c01680049d4f19740a881e89d4748e41f74e9f8cca1ffc3494e9d8b86487a74dc3db29953a660b183dd06813a5617182e701465452742c3af29f539c632181d09ccb0f941ec83e31ac2319c7328ddf1bb24b5c42688411d0a18bc32486471ce13a1e1ce83930e820b0a742c3d91cca377c3fc83d907ca319c1f18d611bb24b5c42888150cbe03c47328ddf0cc6037c1ef8dbb0d221a4c28895791bae12bc2858e5705a23fbc9948fdf02ae053c6ee85f316c13a0e02485712aa9399674183e507b2319c1e283e31ac2037c32c81eb23fa23b4336839301e23764732851d1d0a14b47fb4e858c9e077a741c3e507b2319c1e283e31ac2037c32c81eb23fa23b45f486371bb2147433c4e7197d2375c1dd8e6781720742732cddf1ac2376428e82ed1a3a03346eb86330cf139761f1875b0fe1395e32f87f30fde0f143a2950903d526160218984903b09c4411432980561b1437683290102207c40e926d114610542e38e1486531bb401586c50bbe1754a028414864f0ca41c683269cab1c7c3a54e538cbe4a640f34e518e1649e43348245848a07ca727c65b0a62578c2ca44f780a613da726c4891cd1392693694469c8f0124a1b4e35893224d2718c0370da61052711c065021e067c0be41c78bce17942ea8dfc837707140e381ba9c374f7c1144e198d8a11b4496498b86f20a12492ce771d02115473d44c18da61302418c6d3006e20c2454c093012a06c4143448180c21202260c037098120c6a0e831128d9035e06b8e131d0e3a12315c0370da64bc2260c41324ba4bc206bce851062035a240c6f7115103d6369948281af01dc7428e2b01ae114416c8e8308ca11c470d8eb7124a001c70c80f51c6106ee0ff80430045035e7418e2b1d0a07040e381bb0212) (q (ReplayFast.packedGroup 6 0x3dc7d755d580225752adcc735077256e2bfcc6b90d621eeabfbd73d2feb4c34a3357f38026001c0a347dd8fba4942bcdc1c32e2207da71ec3bb1082480c7388e3d015e5e6ab75c1512dd63a9abafc3bf2ebd58e698197d8ac6758e4b19569d879e5a72bf8c6e50f3d5fbe3c1879f0d464ab2be8c7972fa14f7e32693de90af020442b92f0afdb19340ef54f7877e53dabf5d03b207a1f3c80b57e980d605e2bf3c6e104415c46bed83a4ac735c44b1c56a384225a8abf2c0c7026e0762bf1c33706fd5f6e19d97daadeb0024b7a57e1834a07cabefc009000e03b2beec03d01214be691292f88437086c85057db822a5f663c58306afaf0bfca9ec3cf2a7953a61d9863d29d15f560de81bf17395f3632781372f995d2e0ae974aac7719a4b1d562b878258aabaac14f2ea93b1632683c1018e3b12bbec1252ef94a5e94b9772afa719a49b557d18f2a36dabe7c3a906295f3606481daaf97058c0da57c9875e1f82be3c53b0c595f16b8c96aeaf870b2419057c182ea0d2abdfc7a122595ef6298840b0a9d50863119420ad3b213c43e969caf770a4c1d88808af7318fc9285431877e50c2a36c74128d95a7617f83512d395ede24d93b0af6b0ed43f157b387963904ac355fdae7657f4193432385fe0f1cb9d95fd06455ec6092836120915a1eb439586af5f006c00a95f8af5b08bc1bb8e98ae9f0eccba757aba1860b2440457a984260b02bd3c12d20ad5e96109828681d7006c00a80eaaf471eb42e387d2af43006400980ee90d721ac489579f86a20c92bcec64b0c5a13642be579b8e560b02a75c3cd29d55e6608e857ca8731754a1c5259a4b24e0abcbc7b926d95e56020813eaeb75e54bad8d9aaf2b0d8c1a98dc0af270c0c1a1579185fe0c4abc7c22f07b64932bc6c48901255916b228f84abff0bfcaff578b8a925052bc4c7971e5157fe1a795feaf0f401407e8f1aaf0b0c141d257838032002c06857818f3618ec0949526aeff1c6c3ba577d8252303abbdd73d248e542abbcc361245a4e0abbbd2472d7d5dd60ff8201050d5dce25785170a155cae096972aaee3084406582c0aedf00e406857298c865ca2bb6c75b05c55dae1cb971aaed3149cbb3c71b0ef95d96070939caec703c47b3568f87be5a3abb0c3d32ebf0dcc1f7575d825a1e6418a575b86b2363ab65c3dd2d955d4eba98e9aaeb31d14babc72b0ee95d561e7887923fa0c840f2822301b60b82ba9c3a11d815d461b993a8add35ba4421574fa486223cba6c36307d148661dd9218ae970c04760567d8a7214dc18342db85b659f29d2c37301352036020933e8257058c9d24121824204ac40657498ff659baba3c84912864942ba2c6db05815d0e39584f0ac83149cb2057419092250c9195729ae5248ca90cc84124064864187920aae7f1bfcb0b573d876618f409681ceaa9b190c096954cae770f1c1f452458776190c420920324895ce601d813ea8cf0f3ca3357378f2e3cb2b9ac6a30f3d491673892450fc154de11f95370fed5cce42081ceaa7b055c32e83252a7a07a2b98c3d507dd5cbe36b879eae5b22341488884ae57496418a57299282205c9c157278016004c04857258c86549a794c64307763ca47385723891216dab08d61121a15c8620384010ae95c7e06a8f96ae3b45e43de9176ae370b9c171806d26395c66008800701a55c5e00e800f019d4856335875b24295c5632584f50c4e15f2b89d7130bce177c6fd57139706176c5b947dd8c1a165a153c2a70fb9480617182e505364802b88c153029e3222b87c6b50d5a1eeab86c5ed0a6a5c2e20c927aae1337ac4458de49107220c49857078e121eeab82c20304020b8aafcc0ed2bf15c0e29a85ed0c9610642ba570182e205b401156ff8e0a01c417056fd879e561a382c2e705c21c149cb56fb8cd6593ab7cc64b256d5bde1f2964eadeb001c07756f3920a3982b78c5df1c195a7e06d969eaddf2104ae3565d87ca05d4b2e54ed8f5a53b2b76c53d0c595bae42796e990720662569cad315ae008ab73d20329f55b9649b87deadc724dca7d561dac3a58bab70c06301215b7e32d927111a25b7628586150b2d5b6e9998007267d5b66909920aadaf0bb469356d58f7655a2b69c3d703e913b632584ecada3210c41c8196ad9f049caae56cd86e2066ab65c66902ea07dab5ac7ad0a62171c0ab85969e5b595ca304f2990925ad2150c2a107493c767948f1d04ca3cb2a47c753291d5a161e79684ad9319ac91246fb8df21bea916d22d07d15b163d685311d5319747544837906e0672b61c63d2d890d561aa96c319a55b1e31e83ad2d8b049c0e75611849e42daae8d5d12c215b0e1ae837116bd5b06334817303ed073605c81ccad7f0eec73356bd87764862b5dc75b24995ae622b8f4a9e633cc412a8f64ab930194ae442e98f520ba2b36c3bb0c8659b2b5bc0af2d595ad64a187e2ad6707cc03581f4ad630244a15803b03b15abe01c8092aabb0eec90c88492ab94d869b0806501214f7603193dcad5b205c73856ab80ca05f2b54c23b05c55a9e0339396ad4b019c99553ef80ce4fbab51c0c705795a861f0875b2d065892b4fc14b03ed5a760a78324ad3701f42f3819cad3318fc26487e0ad2f08fc93a823d00e216eab4ac3c706ae0fa2b49c38321b55526325954886ab0d541b58357198d0d565af83551649) (ReplayFast.packedGroup 6 0x3e76294852b29c63e9c7ba8f9d27c24ac43628fbca9c71b04a718fa31ede4f8602c93e0a9c73ddc360805b1f524f8612a82cf1c353e86295930f0a5203543b2876b31564f847e38fa10dda035428882610d8e1c4448292af1a520ab47ed4d299a522ee4695820b25e218ac2578641076600cca7184cca7c34f842308fc6a7c33f1c22b93e11fad3e6e1568f9ab157019c01e827301294f869f0803f1f814f8603380930bf210ac7e04f69807e024c2fc842a839b3da429480d50ed21d943b5852b0a221d149f08055315662b413686ed01fa3e447c186c11cc2386c48182ed114634ac0e69314b15f2124b5f58ad8a521dac3b480d51fb162ae2328fd8b1531a142cf58a78dc648129f0c52901aa14ac07e8f8929723d9a7b4c52901aa1dac295936f1f8e14ac294876b0eca1da406a98a71fb2119437680550a221d1407e8f691f221b04388890311464f5470a81cd05ee0bb47b3852b05be4af46b04f699f2203f423286ed00aa1d1436087111206228c9ea8e15039a3da413892491ecd073632d8d29177212bc3209773037a22fc42088b5104a0734266853127c13da617b82ad05da3da4a2082df24920dcc6b058a784da3f62c52c3bf03b1628e22984c50d9610f40008412b1431bf438e54018c9650042be589f8eda3c6a70dc6ef1c35627609396e92d8509be1ed826eb137038428e9818b1330d64b9d51cf8cca0f5c0f94857855a097c42b457f80ca00ec2bf51b5a39e62647a845b18b62540a8cdd19b236a464c23391bcb133464c23791bca39f473c7b08459234d473e22a84631e91466e8cd91a708a6473a8cdc43308b6466a9e6c063012516769e6859ca62b1bdc98a58978502087248ec4cb00622474419477f8efe248a8cdd19b08aa46d2c4ac6450ae9624e313861d0ae96246310868cb11f6194734588d8c9615d2c45c07d1ec162264618674b10f188434858858bca19eab1dc3d72c75620e0a783cf1701481632285eb24096206321867324ce482aba1c8ef1082480c7388e5b015e5d0ac3fd6bd261a07a23edc92b2d2112fe2eb87950c7e14c432a957311da23bc46492030a9e1f7c3ed838b097e2222c3ec3e10cd6508c0f9815b2c6d61ee1f492d30cf561e61f187f0b0ef10cc28358758dfa111aba6c3a92e9961ce0729508b0e319542e68676aacb542c3cd9564839f0ecc0e7412b86ea04aab5ac65d2d69073632081cca9331934a4c550186ee5402194c05506514c1e12a93069d3b070474e5609879e5822ba5c3772e95599e09996668ebb0a743ae56318c6a58c2769c6451da557d61d995f481430184050541f80d6507a74ad7051d2933160a58cc482b30fe40ac522d875a48b2bc2c1c52f0961be7a284691eb160162f29804a2ab455480582d1207161b61dc87dea45b48b40e849b38f2a26cac35c6e30861603606f980cb0d3491cab5586787963a9a97ac3cb25e9598606f9660b0cb004400380ceb0c3196441f884123fa23bc0f581010cf103fe07f8ee902063d9a778d8611de2040c7b854f3a9e63ba40848ff6853f0a7c3944f359e66115c79a5163a2c611648b75863b09661367a2984d1eb1618607c80fd1dc5617e313861d0af1617605d95b8b0b7006400580d2b0b3044c0a0584f83fe613ac2bc4cb1565615603e819ab0a711c48ca5851875a0742c25d84b233a11648db584f84060afac26c4571e99612e23284712319605658c8b1e9827605417c8c12b0930bcc67a584785e62ec27e5c2ad05563f2a66ac52319a94dce36e93730e8544ce36c842e94070bdc5014f21a2663cac1248f20a267097c1299132b08b0ebc513584382962e0293bc1ff24ed610605c8b88b07f60f452182ed142d60f617b82f3141960ee1ef8340b0731aac35b8742a9e703f40808f0e8acb1594a794ca399460be41788d609947328c1798cc8af2755a41f293c503e5572e7428d74a4ef0804142514da35e47142328f52a27b443437690f0a26b1b7c2145131869a0fa2791c3df0f665e4a78ec65924ed03fe07e80f91db903ee78e80fb01fe3e2a12cc5e504b103fe07b8f0e81f703ec07f8edc9e3f01a401e80949e3b3fdc7b381051dd12e0632c95cb03d12c7605d80b7172909beaa387f684b317342eb8b8084af2c741ac8b1e849b093412c8257049e099c78e4259849a09bc12c8f1c84af3c7c12d9130849b095c126824b04c63c72126d14d049a3cea12bd13d226a095c7915837b06e60e412782671e5560e6790825b226560de8a28f59049a4542c13c5ab03e5606ec0d9826b06b60cc7c581031e1d60ce08381091db960c62e685d71bd960be22686af0a8160b60b285f50b6d304e17b8c12b04b0bb46b44c8b99166092860c2d3059e4302c15c8bb0cf160a632c8888b04f30ac1768c3cb04b609417882ed1921609667982f51941455616982cf22a9608e35786a30f3960862f285d71625607ec0f82f305f23052c0fcc3d05e23062c0ece85075e48bac0dc2f705e63092c0cc6590796605e33c928103d5605660c82f51855604e12a9342b023178463358078bca601ac07ce4103d560361e88490b0170bb46154cd58a423352c04c5211bc5601e2eb8b66b00b173459a55cd8cb20f2cae64b1985e60be458c5803917619eac00c92711a2164a645c2f705e60be464557ff8bca1f5abfec2f32ff70bdc5934faf8caa164a79cd0131e72))) (q (ReplayFast.packedGroup 6 0x39dc912496992d2280632186a90d721004541977b24a21e7c57689410af6205c08e96bc92d313b427c86a90d7225a454187970f3e2804bbd85fb15d928060e48021001e10044bd8125027e41c24edc40121bd25a620098c521bd19be292896889db13e474084ed13b619bc7df49db93b613b42888a0115ad13b64ed84ed08022804af78aed21da39dcb01c6870d024892af7c4ed13b60eec2fb95ef1282205c73355ef8c8649445414a018d521ae42a1879d1401487642188cb0aa12806200879521d1276e27685c10c86280428a94a111de276c2fa85ed15b65b3c4b84a0189da190caf788ef14024872af7c5112bdd3a0627c84ed248e14447408fbf15ae190c90e88ef2bdf480c72d8401108239c4057872b09e21474563521d8b8219dc4ed86570bda2b6a7dfc4ed0a2217dc4b48acc95af2bb456b864b2bdd3a0692384f9312a23bc500c66f09da170432196cf140217d44bd86770cae25c2500c4ed0b82190c4e189db9d0219da337c4ed0a2217f44b496cf12d913b627685110d2a1fe4276c511080219bc0e486a90042005c00786b9003a270c57684ed15a6491c54180d101721e5c3cf8fbe93875dec54149698c8e57ba337c511080219bc4b488ef1082480c55d94a11ce2482c72d80af0e5613c43ca8acc8cdf1444200840309421c3425184070ca6196432b866f1d02580c2da814b0f521c6c3dc8a01305a06944e1921d13b5280603b89712e860dc41af8a00ae87066c41e89310fad3a0632b865515c125a632186771d02175c4b454a18776210490196991ce13a0628884ed0a3a14845634abb9082480ca5096bc92d3147456d44f9ae862b0c4b486431d022aec27c98bd11de630c33c851109da2acc28a8ab6a48f131c262966c957f491c72d44f992d2100c20090e121e213e4477884124062afc7388e5b0c96615a27cd7431586190c33d867709f22ada740d743158625a432181c90802150cc4390e11d026254477867b0cee144432998c90ca24892c4ac84124065af42a6920ab10f5d0c2eb8ac2ae8725a47228abb0f2a25a47228abb0d521ae4200920b1282205cb5e879d310e443a722c401080e191472285771f831e3c75fc11d2cbd39162008407312925a61dd81c9001e100400e85c12e862acc4b480d10172399c420884911de250c7568e5b1586391434586870d023afc9124e4588023f0472284c531963f32a41c66324492afe20084071082480cb5e920b023a1e3c2be49698b825d0c55998c70776190c55f8969158619dca4188eeb18f633c55f8969318d633e32d8ab692d317cc2f589692d9e2aeac66c68b1d26632aba1d743319263344f181c33196631ac66c65f156d6326af78647318f2b0cc61c657156d5d0e32197430a22630cc6498cb158619dcc4098c711de192c4208abb0a9a5af2c65c67f0d0a4892c64c5110c3e631c561868b1d25631e3218401080e19dcc4088ef0f1e2104b5e811d0a9a15f455d58c3b1865d0e32184012bde191c56197430ced630ec618ac3318b1a2cc5f58c38a22100433d988111de1e3c42092032d7a39c472d811d015e1cacb8a8795157557be20284012bde13bc39598c1815e59b22a3c5470a92597ac5fc40121d913b62028401080e192c2ba84ed09de1e3c39580af1e5162f690188410802482cb5e878f023a152c2bd8abab177100c200847508c6462ac5cc62709d962de2a6841691ab11c436288d490af1b3442b53bf80ce4efac5ac0513169506e07988a3283608aac5ac0290312098c04058b3877e55c2c58c649263a19943485485877e3b1a844c6dd26790c76263831c9f431b2c7d04589a90a443487f845d21e116162c290890b1243ea2c2c5870b0a424ac56d8872096151c82b58878a96152487454e38aee54e42bc54a78d9a4e12a42d48522021184877548588e6116c879547f8c8a1a3aa28c25d22ed507e363826126894e3601b8414a70b0ab412e92f0a4d31604a0f5253877648bc72d4fdb8362025a74bc0651d2d096e12d80531c3513f602d84fd27a93e860188fa09c470c5c2c08e2291ab2414481890924da228c41088d49f8f49a433a48d58dda00ac9c68fc71c2a39b420985310cb612bc31c88d4804f0154013818f01013f66023821e9f8f01440c48f9c96b71b14238938c927324e45ad835916c13ef69c293149f53043c0d1817c9f4f1bbc0298903121203cc4518821271610fc0a98f9c9f43132c2094f9d88e2529a7bfc5a929093dee245947e89030b442404f698dee09249b388610c550736294876b0ed203540e68fd89a53019c13b8094839b073429480d50ed63b9c29480d50ed21d943b5852b261e3e846948fdb01aa3e740318f6924a61b047e38fa91f821bb403082551c361c441638905120603bc078926d1146002433280931ef63f5c3428fa69ef74da49e78f7b033e3dfa7d3c0630dda1c4448188a328864c5400480190156160404988a90bf218b411086a70a813e760318f691f393dd615692f09ed34ac401f842d085651647b480930dc6191414381ab310e15e2694cfa10a564c3c29480d50eca1dac7ba8d289f3b3f1c22b8fc09eeb4c3c7e3845708c23e1c01f842d08561a943228e451fae19fc7b485590c5a004425d4d298a52035429585111f3a09843638fa70dde4f843888f75120a0ab49578d289f4f1b1c1308fa71f460ab437694511a51) (q (ReplayFast.packedGroup 6 0x270c13d886f229e466c8ca89c30ece1db4492919f09f61c7c48f486f956e103422990fe881b21bc5008681081a0a048a48ab7122601844378a01081a39dc1238401234e477c3a6885501e64dd43b491e0922721bc3408a01081a09ec8ab486f8ee610323a6c2ad0c551a0e1568f68881b39dc55b8a01048e1a04200868310de467481a91d70d96383c3b591d90de61c7c28182d31246247c3a6891722a21034957827704e645fc9c2914490df2adc22b840121c1203e1f095de8d07005c3408e77156e28041238401003a1a0c25e80ef058e278c22b919f0d8238dc8d08e4504ee09cc8b09141055a4e7c489880f10de082c1b182fa9c8b468438f86ed058e091c8a78061276e08a271bc76b234d278e73b801d002e1a0c07780ed13c61dac8ee49e3880246741f084bd001e11443408a01048e1aa48ec89e33156493411049e3a3ae1b2c8a289e31c8a18aa3a6d1d70e3e091c48f874d22a2245c139890d13c64e7a341c4510802100c71b8e0f0d0614b248fc6f3123d39ee30c91f29cef1dbc3b88e0fa3ba2adc22b8401234d2ade20190f09403100c87884510d621aa438e8401221a115c87049e3a28a0ab48eb49db85563f424e1c9c3232a115c8e249c388ba114c8ce4925a392114c8d046cfa37611648d146818802100c3678681113a1dcc8da489db096118c23c846f231d1b3e34086cf0ee6227449249b38cce18b244ec403080222744b4c45508c23d1a340c9c30d0124962018401309911069bc8440913b3d043f3c46d1e9d1b3e201840123691a1e87090f108b23c42340c40308021a047a28f4d08a63d4a340c40308021a0422f846b23191a062018401232a11648d745898d621ae40b296d48a8f0c3c35486b90ff2151c3228649136656da2a3c30f0a8e1624a4146258a8e2adc32498cb002e101420386830c5a62c4332900501c2278a2c4c1c1134614ac0e086250d521ae43d389b30f3a3a2a2a3c4030802151a187c403080213b418785478d9e16244928e7b08a6151a2c4c7e70d9e101420386830b121a04343862c8b13100c85c8e330b111a0e20284070d061a2431647e78d9e100c87e8a0108aa151c88946cf93b6100c20090ed21ba39dc22d960321c10c3e2768451080610048388e330d9e4374871846508c23c2c870830f0cf623bc901920b0fce06c43e590c88fcf005c0078092861f2a0c36784010806437427690711c66438c23090e108ca3c2c0e487e720960494187897b036243223f3c021001e06b409f430f8d521ae4200830f0f3e43a2367c4ed20e238cc22880170fce116422a8457221a3c4c70790d10d9e02bc73893b11082212482988ef128619ec905830f15051b3e27687e708ae41c471984512202115488684591e26383c868911d0042005c007801d1f1e00c485293b125de024c829908f0302043436788ef0cf62a0c569977b12d22bb2367d89524322274901989524161b3c20b50a589961dc488a4e0f802e003c70747e789da41c471984510806005c00790f308e211b478690f10fce432c707c1b101251f9e276840320e238cc87990fd08da43c42008e0f0d52101435c90a50f3a15943e287e721f54296276840320e238cc87987cb21f138ce2018e3321de1dcc87e4e33a14a114422c90e522163c6c35486b10e3a1dbc1238283050209ec3b4912321b642d486391290d9638ca872d0a508b2114435886a90e3a1d9c12387730eda4414787910305060a0413d86cb219a42a485e8e33806e01847199384a14b1004876877321bd41c627684510d621aa483890a50e3942e6233845321e1429627690711402100c20087670eda42e4235924708a643d478690f70d960a0c14090cb214a00dc1568e45270942e612390710806100486e90e721ca117c27d86f30e3e3c2c13d90b9123f0184168891f26e941c6201840120e2437422e90e2a0e3114c23490f29403100c20090ed08a643f24e1c9c3080610045004e45abee4e7a55fc4712d7128065008f4108b63d0a500c46708aa3d2a4e1c46f317525a635486b90f3e101420084070c9615f427a811d0e562afcb5e466fb0d23b522a2cabb2d7d13b674084ed1402270c57644f98a8a2222276c4ed09f2151ec668e7d2c06442a27cc547001e072400e84f90cde034450084ed159a02e42958f8a8a8f1ae450086a90f3a25a42a38795221d280627c8a010bee39127dfc3e103e5280674084f9140217ec4bd9729150528065008e8189da13e43218fbf20e23a0427c840111de21049018e711cb602bc395852709e141c64b4907111de21049018e710996396a838c4ed09f2190c7dfc67b0cf2194c32c86550cae100c20389ed15c217947df4e8189da13e43218e810c8629be477920324a229ba55dc0b929b525a6276840121be2aec27689db12d213e43218403080e39c442088ef0cf2194c32c86550cae27b457098851f7f60b44b84e818cf2194c7404ad78f2a620255dc0af317e1dc405c84f90a4e13b44ed896915ae186427c8643039210043288e8111de2aec2fd85ed12da2b4432a8ecf14dd3a0620184070cf619e4a8285e50cb22b444b6982d13cd2b5e202840109ea2b5c08e955d2d7a2b34420884911de250c33d920b0b821e3cb904ad78802101c56b8941117619ec2e085d70aee2b3256bc3bb0802101c90594fb0f1e15f456649db93b662fc20086830d12) (ReplayFast.packedGroup 6 0x3cc4d800f05ee272200bc00f061e070431a80170806279cb64864d159a175c742894111761aa2201c00f0cb2100c3268acd0bae20447424403838248943338ad114de61c200ecae1003a61c200bc6350806003c18781c1002e5b243268adb075e3a144a0894311762254c38989915c257ac544401d91de480c9288a72802f003c00b801d01da0bdc1798a2d14aa1ac614a858987c627da203c3630f2e1ea43ed4403861e100c0e096c9001e195c28a867911de480c928989b13ad100e187864d0a2a195c007867911de480c53c969088034b4c1f4430f861e100c4dc894d11de480c31a8400880716240078403132e0ebc31a9899111e480c20044038cce100c20386b0929b18d4c3846b98a2a19e2358c16b1cb1162618789ad129a179431a86570cee162447746a98cee195c5634589a4060c3c200d2511321075e130945082ef19cc010d4ff11dd003e007817703ae005c00e80ed002e16243fd83d92a46100401045898ff60f643ad8e5d13ee0b94411840d872e5562200c2f505e2283a010c02113f5075e0bb801d002e03b40078a0505e2291c3ad8a052c1a0bd450d4177803a19ac1f295ed001e05dc0e196c9081a193455381d70b822a8c32b8a050c5e19ac4b8875b2586100433987a912ca23c41b888132add10362c4817787ca19ac00e87fb2cde57b2010c2ed13f9003e4b88017003a003c5518177152e178420689df01da574c010440d952e103433681c32d921004304864d0b130c3c4ce440187ca19ac00e92092bda07cc3ad858882ef25c4007840308021c6c0bb808f1c2212942fa85fb0a4e2aac55384bf153905de4b8800f12ca1794551865702ee070cb64862f0cea23bc901925114c905de4b8800f12ca17945518657002e00744ef80ed01c200847fb91fd0a4e23b454e86330ce9008696b96fd148e2a143ad95c0801f1fec9d287fb2b2a005c3588a410eb64a3400e80ef0e8a4ee435486b90f3e0efc1de9717001e08840108401027e4ba4a11876902ee273c14480930936149c2bd863513da2562520c7fb07b23abc3f886672ff127b620184070b82248c12c49cf8cae19644f649598cea23b48fe9271139e256496c8ab307a229024e7c9ed13ce273c7bac0e32ee53cee33a88c32be92bb68a5824922b525c64b88aed0ff61aa435c879f1e6b1e5c8964f258382193c9124e81866e026a73bc5e531052bb628e8aa292e31474539496d824a06624acc65912da25644b892d7095e039428a950895a70f641d24ab383d6561c06f8a54955f18f43cc922095075cf4a97855289db13b45414a0b9416458c79d4a3985922212202c40508021d0455949bf86c61e5c1d78e7689db28e45768aaf075e13b40108017001e00743cb8363061e26fc8fd8ad30c7e39de928952712860e34a514af18f36415a51ccaed155e0bdc51c4aed861e560c4df4ac3b15a41424fbc75b05cd13b627689f692f7484c51344ed89da25ec5618aed02522a0a561c11d080e1004326857d0d521ae43cf4a9387ca577a505cf3508ca11c48ae47a3a1ba1644875479da1963c2423290d089db13b435486b91d0206c4541879d06ee282c5618a930bde2bb43d187991ced2a4e54986b108061ae42008af10f761eb478c90eb08b243ea73bc40308023c5c73b90f894172a4c35886a90d7217d42fd8af10f762bb43d187ad0f3244aa3cec79d155e0be45054e8195061e7455783630d521ae43cf879721ad39de22c90e89c8b0bfc1a987ad2a791e763ce84ec93ef0c3c4df479da7521ac43548017001e1ae40d8837506f22a0c3cf8a0b272e087c3cb84f90412543c51c44f9a272094c79244ed89da560c557879d13ee10345618407080213b4a4c8aed075e3a144a18895144e0d8c27c44ed881a13b44df479d823a1aa435c84010f3a3f54557879f0af63a04576479d8806101c2068ac31eea047435486b9080239dca4c97cb15da1e747224fd5869a1034561811d0802101c7ea8aed293239da7eac403080e10345618f7515e21aa435c85430f2a3a143ce893d102639142e3956702c646ec2c8909a9eeb19a4c164e8186ea3b5c7224e77937e047435486b908022a0c0968aed0f3e15ea722ca930d621ae42008af10f76171c3d691e320fa15348d24a798f2a29e271bc3af2d2938ce28a92d49c1f230c33d4a798f2e29e255bd77324e220fa559c64f019a13d2510c8ef0c4b480ca8544f98c4a2a0a0ebc625155e28844ce864f153a14843268aa70c5e10045518657095e2adc55981d71c1e19d482890e11cfe13e44764e0f8c4a175c5574ab78c4a2abc510899d1546195c3278a9d0c9a2a9c3128aaf0d521ae4200879d0bae1e54ab991a311de132c85f4ab3944226743268aa70c4a2abc35486b90f3a175c3ca8fd494431894557840d1d01268e295890a8c4b1fe420686950a5214ac55986251f2e02e405d89a3108e2882312c6950a5614a4007801d263e18940684a018ffa563a4f1c0e12009270e2c2908c924b19842db49238cce16da340c3d72969103620689c308b624944918e330d01248e20689c308c2249449184010ee6438a4e1c401124a100c86e4925881a11542368467080638cc8794923881a100c20090fd08aa43b2489c66510df192434846cd8d9a3dd2340c40308021a048c7847323151a06230845b232d10363408403080228041238ab7081a))))) (q (q (q (ReplayFast.packedGroup 6 0x285a4e2c02f05ea27145014a1d824a3de2501c9ff0d561aec3cf87971f252716006801b019e267c17a8a02933f0704a2746d18f2e27fa017c6d1005e02dc05783df1c5648f44cf8987077e0bdc521499f85da00ba368c3db0402080cbb6402f805e0f7c36897af07be4852368d43d13f200bc1b9983d142d00be4cf8a1d141a00bc1ee89c501d6037c7f8402f8402267c85b81ff214650f44fc86ab040a0c5c1a18341005e215495780f3120a4e2c86593c508a21c6ca5f90d0805f00bc97886d1267a435a50ec1ff133e428c10090b7287a27e41028317058e0f6c7608343143a218c957820d1462434a50ed38b044e432c3778103278a43442468f08933f50f41a6899f13f2287451483db1463080410197750ec20b8a514c99f069a08041028a29138a3a64a424a29933e28340f180df01d628a44aa948312aa392c006801f07a648f41df8983027e28440928fdc945307fc4cf8a0d01be078c0758fed1c960d34a5a8a3129162134420983d142e0f4c91e83bf1306284418596bc943b0d341008205143a0f7c1a14a1d933e0d3410094a3287a27e40ff8a1d011e545250ec99f069a0804a5194b514621acc00a8a1d089a293c85d84351451293e1a6899f294608041028e99138a293c0708a28949f0d34102943d133e27e418b820129463a6400a86b3296a11345278ec1029628744e28a310cba1ea40f38851109e205493196691451293e4e281ff141a03ac06f8ffd1fea3fb4527938aa96b0814a0254a3933e52164aa83691421520e1b78a1695930abc15590ae933f267c564810303fe0aac7824ac9801a00540498091069a29ae38d9774933f50f453593eb016e07fc4c68ac9011e267ca41819f02d6069c4da85d121560c2c8285483869a5146100820530752b26a1e8a6b27d60d3493b4a6ba8a202bcada834d0402081474c80bb002a07fc00d948314d6521478280f701da3fb2535ca6b0f362b22a42c201040a193c85381df033e0e4c1a05483861a515e3ca8a74a8a302bc35586bb2b6a1e940ff82ab2161513e1e983bf247950f617a80af0257091c100800d040600540ff90a105f20bc4a1e8a17141a0f7409582e301221da4c1a543d85f20bc450b8a0d07aa5eba9f5c9f9016e26029dbc2ff2f3d15be852856ea72f1d6c3fb538da172508a56bc5d715ad3d064b48f40a70b0b9cb8290b8a6bf004400380d0a63f5ba4b5e520d82ae0d4c3d683cf24194c6e2e396c49c8339040f44f3b8cb218dc2f18f3aa627190405c922ca5a718ec41252c3a1b2433c3e190d0956f2adc733529f8cb6146c21a850ca343468441f52978b9649fe291867a970305442e78b80a49712bc28b882b1172205408584cd0a0e01dc2048433094d491e2ed840b0c72155a912c6d724dd48869408a72a437173c33b51d9877e1924a6291d923e5481e0fa96b31d8d47de32a9138a3c71ed43d886bca3c3173c75651dfad56002c97751d9a39e003c94951d78cc61ff41ec87f29c4315e47108574a39302bc42351c78752190cbbc51b5886614bc2db51a586de0ebc35451a39082480cb5e921b0fbd46868fe92d6a33761cc96b51958f2e0d8c3ed517f8c92563a541c63d025a2a0a8bbc08b010a008a007c0a30082003a8b1c1f50726077a8adc295249a0e4c15f420f806649b4957820f271945460c18ac6a29f01bc22451458e421c0c35e514189e247bc85451398c6219da002c937128247f440b81eb2d7a0014738512387ca48a288ac41b019213ba882c3af29f6484c71b51038d8a1bac265944e8e471c8c87bc0a70975003e0079206a1eb003ca42426f801e09ba873c00f30f94396007963aa17f003cb8042c5801e0b1285cc00f2c6d0e8e00783a2a14b003caa3509b801e558a83ec00f2c453b1e0078ec69d2b003c74a4eb7801e3ada838c00f2ac11d560078754a097003ca2b4fd5801e57ca09dc00f02753f2600796049e4b003c93f4e59801e4c6a724c00f26251af600786bc8047003c0114e11a54a1ab425d4b1b80d24faa570c04729292b6e56d8f0d08aa3c2a56dc46f08c64372568c63b2ac92b3601f842a958f00a402880809567043c0cf803b1c912aae3d083310aed2a9e033827b27812a8e37f827b2d4d2a76049803b03c12a5e13b8fda95131bb4a5e46cb8d9600dc1569620950b00ec032819f012529e60899229072647ca539c51d23ed29be1e583ad0c6e61840e84a658a6a17ac2ba4a5583c215dc2bc80450dc613642164a47801e0b0c15f80a3253d29068428f0903064122516ca2d163e0d8c58d4a2d86d20dbc65841bb801e06ec05f4a1b80164d7a507ca0f14363f242628fb8943713242659194941f471c7e884c7233d281608e91f093fb164487849fb875a62624f6c3a906c20fa24f3c6630fdd277e1ef87f493af199ca8f48f38bca23ca4e7c3d5249927261eb952293735bbc47749ada4960974b08499da25a42c43b882ad223d265e2e695dc932349442e6950c92e30f643f84965836206942dd4725877e1c9248ec6cb1239256622e84771e81151e31d853102525592276c65f252e4b5a007c00f0a8e13b24a6d17722be115c8b548f39c1e57d2260c2ad09810fb61df83ec90233e340818f108d53619c202d1ff144d100e2328f42861f50f433a401dad86049c41b4017917223ca007c635061e005c0e0864f2d923c943338405003a) (ReplayFast.packedGroup 6 0x274a1a1c9530686597a4a4c53115051ade3239322880f1fe49c3401b935226d44be8ea513260f1c0e1898d0cc6101c4a4836f0d6e006c56d85eb0c8a14d431684bb1303198c861497d935226d44c68663080e25241b783af12fa0f2c56d85eb0a6a2604513888d23fa0f2c72092d90296264c3dc85b89353101c4a483af1352590c4be49a98b022634331840712920dbc35986bb07ca1fe44d287f30f7626a44c3801500362874077957a934b198cad8498d937618d44d289b530e223bc90192511319269620389bb12920dbc1d78201040a26944c98ea507be1ee44be834b0796052c4d749a5880e25244dd85e50c6a38dc44988bb0cee195c4d449818cbe26a2203c40713260f1c1ac8adb227e2a4c89f85350bde199c4c0840713260d6435586bb12fa1e7c4c6879705fe41fc75a89bb0c8a48142ba862d023a549c31f89a509a64cea89fc40713260d644c086b30d761eec4da87ad0d561aec3cf898d0f2e461a4c0c40713261acc35586bb130226d43dd87ad0f3e26343cb912aa15f18ec3ca85c70fb52606203899306b20f1c1d78981029605944be90af0c163902857c3af080e264c1e383591302052c0b2897d135e26ec0d08359078e0ebcc4c8adb111e48149019652935f19647204981930226ec4c6907f152625f24c0c6ab0d7626043cf89ae9303101c4c983af131a49444a188953131101e203837705f226024d7c5f30cc218bc31d89af2a3e29944cf959e880f101ca5a89b4a0ff18d44bdc3af06c625ec92844078402081483f897d2a0e058c1ee89bb0696263431a85cd080d41fe83f898d0f2e42bc4dd834d07960ebc56d8a270bf2223c33192030fbe18fc4d290c38ff23ae2857c6351f2242869339870a0ff51440a5865d07960ebc4c683631c8140362f886949ffb198ca3f47618ec20e34bc04fb385fe5e027cfc2ab28293e4631a96909ef35b641f44f2f8baa1eb43e94973838625ca793c15726353a961ee8201040a05d47524efd8cae19da77dc5d722713a2e90195969ce719842f5868c95e319642f28aed8c6a19da56dd81d135d290e2ef989c946b0ea41d58a109463176489c497387ca48f21a1c343148625ca1a1c343146229d250ec01500364e1c19b964694071fe4acb8a34931716ac3034983a71255a24aac6592cc11b4616982d1201902fe1ec80be87d71e5c4e942858a4e564205fc6ab0d760a1436893a9017e260c1df83eb13161e7c00681ff00362554501872b001a00544a98a1d0efa024c527c493093615ea50ec6b30d560a0c38e9393093e15ea4c5c6d12752260c1df8a03017e0a1435586bb03621e7c50e8953131615ea50ec6ab0d761e7c00681ff0036255606789549317260c9d483eb06f21b44142801528b20de435993930e561df24c1c0bf050a080c10283a503fe0ab473940bfa7521b441018205130602fc1d249838d561aec1df83eb0f3e3b04501898b13f20de44c190569407003400f81ab027d262e10081ff15d9255615782ad1f3d1b4614287fb265e026c1df89550da21aac10086bb03fe1e7c27c89f9055a452a368c20103fe3b0436882ad1e4e094c89d49558d56003400f86bb03fe262c98c879f12aa3b0415690b492ab07fc8a5907f055a260a4a9c79728ad13e652784f8861b44fc1558fb2850b035c91e83bf001a007c00d80cf061a280c09f8955050a4fac4c089ff143a254a142c30d077e003400d80cf040207fc142828915b629ae3b7983492ab007c006813f040207fc17a8955130601ec77d82491df9280e006801b019e080410181ff13162bc417a82f1141a0b8cc1a87692141262e10081ff13150c361df820103fe29ac501830d135a2bc69f589812f1227fa186c00d0036033c1864a03801a005404883bf0d561aec0ff83eb03561e7c50182f5269a2842501c00d0036033c9f58a0294d70efc006801b019e29ac578977507d63e5c083910a95e30efc006801b019e0a0c186c09b0eda0c32535c3bf001a006c0678a6b15b65dd4186c6bb03fe3e4486990af15925cbc508830d223d2b6e1df800d003e07fc1bc93191f224154564898294d7003400a98390ede149c04983792ee902fe00680150036070406780be949f097c1248f2e9487256c0968948946304944d749c582522bc2343cadb0d0d267e359801525751d86a85921313d90d0e09381291319075603e85dd003904ae31c84af292d03ae1d99778805f04ac3b0802f07be081410080eb1422075474c800d002a29ac04941d5af5e0bb451e402f8f2e00ba075c12b0ec249da017c3df005e08043b0820506861aac99e402f8ec200bc0068203040a07fc00d8f931d16435c85880cf133e03ac1d281d520ae0c2c4e28a1081d7080486183dd07b603aa3b0c12b048e00bc35586bb062e0dcc5278a310f3e290caf583dd03fe42c4006801b019e080c0e08205074a075482b803301a660fc10090c303fe42c425e86b304060054171927921f24e2c431926d255e1b3488f84e909ca1d84874910725da4462521c12b0d561aec3cf8a3100360dcc00a8a4307b657e2521c201218603ae0759001307a0b3c5214a3182560dcc5188ec0949f1aac35d879f1f26293c760c7971421293e35586bb0f3e3e4c518c797138928a63cb895a938b0bdc53049839422255409289828257003400d89c513f228a4067812a945327144fc899f05f2)) (q (ReplayFast.packedGroup 6 0x215407993750ed2449a095c08101423c644759109093a10cc124812b0456436414181a5013102860849109014228760818f94814300a404082490142215447bc6cd09ef1dbc89040a18dee0184079822926ce0b1c80180a301e2510c035937e8103446c27b80a11e32040c04040a1a23613dc37b88eb2212272c05044f7a2361bdc124820704461144232845d08ae118478c910921d64444050803f115238940318855200603cc9b340a1a236081c1118f9501021144232845708c23c64875911100721384454935f2e3252b432683c10ad647ca040cf950d8e1bdc03082491d1a287478c8029145203cc47b84f720060b1c05180ef00d6424ca0d80a1010128a63639380943b1b1c37b8249270224560799487254e400a475c6f704924b8c80188eb22361b1c9a289cb1206521c7ca48eb849251148938767225d08ae115905901ea51bc42a885d2222228c44f93151c6216042a181a70c0908ae37b80611566218c452822b1c464c522c7c249126a04ac03292ef012a024c8888283033e245486c412ba1f60924095828326ba444418dc5bb0b0a336a095d0930da6092474690d911d6502418c88631f7a49b4957858d0b1e38c49a8874d0636145c0954915a8de41623c9c069040e088c71a84832236025404986c7125a0a1c0d2805d21251d263e590d88007131438f86eb08d21b141fc84fb0e92628ca179351081e2294001803521661e4c82c94b122551d2627d871f113224543a44a178f9e444250ac7cf21b128460c8818b20b2003c8494a0d82123c62501c007089127fe05384d7258d27e60e086670a6a1e1c9ef492b8c6a1e5c495925093df10b421789e989ba134c98549d38016001c0be49cb84c238ea4ddd4b30c9659c4bcc498d8cce2632191c3a906450a163258284936b19ac89149af8c9e44524d4c3cf1e4d267e0968aae933300d4c5b496988c625a24c9c469157d26360b59796930f1914739497380763a5a4afc3e3272d256e3228a6492a7127c553494f84ee4efa27ec45d09f91b5e36b933c87470e741d1472389b61c8a4a3c489261d028612480a090cf5accb1a4323869e0c8a3d2c22319891aee1d495fe8d670d7ca76440186be50e2185c65b2cc90c26335979285df0f4cbaf42cd8cce478c3f942c9827258aa102d64f2b6900be14a946c8037100433b4005805e006c00242038da240fc167915880370ef4c27872b01ae080c1028ad2800b00bc0ff82c9309e0b041e080af000a219c00280af0f4a006a164c015005e0bbc16483c50e561d041798a4b075e18fc3f08943112a0fa41b18a3c85931cac3a082cd0d760f0416442cd840a080c06b8a4b0d660e941e0898685930f2400d83ad037a1cac10081ff1cb6494c49b8941102e5af400283090616221416482cd22761d8c89b46b3817259b2177c02f05de1aca35dc72b01ae48f2177c0af0e560bbc54c863f0d751ace017820303fe0af4017872b0e821acc54c486793321e9632197471ce11aee35d893f1172530c54f46bb8fc20ed453046b38c7e0e9c1e087e12eee2662177c0af019a59b44cc402f817e285c01789f905de1aea017c6b3040200bc86d9775216e1d9c86a82d10d770054506402f805e1aec05f831706fd1aee05f8a1706ee285451a8a11017e285cc4c888f2406223417f83c7040200545068a031d2228e486346b3817e285c1ac802f805e2852355d0c11ffe0b447f746a980ba4dd48938867222d19f61a782ff2f9d0056100820300290fae1d98e668687156498841f98be65a2a00fc76505c900160028a60802b0f8cbb6400d8b963ab2002c01b000a1aa452d83c7129d001600d800d0a86005453f8005003e0f741a181f914520ddc4ff8ea5040207fc53d85cd0cd659d4bf08f2083f3006c00a8a7f003e0f9c0ff85e51d4a07e21a1c01b002a29fc00f83dd07ce080410281ff1d320d044ad81750bca07e653d89731d5a0f0c71e88ee803f006c0068543002a29fc002863707d60f2c00f834d0f9a610ca28401f802a29fc00d800d0a8600141f583cb129d001631b8947075a07e4b2f8f91126e25044a191fd11762254c38989914f6296c75289d30796196457881eb0cfa015c0868004801b005400d83ad12a6003453f8a750c6e3e444a0894311762254c388efb313229ec32c8a5b1d4a274a006c01f001a051c00a801b06865dec574434392a61aac35d87a52f4e0d8c31b83ad246641fc7bc894113de0f1c45d8a8b30e23a9457240158d66005400d86ab001a007c35d879f027e48141a146b3802a006c4af86b292fb0eb47bc495f869a1aac35d879f12be254c1d6897d1ef20f141e595df13dd25f61d68f792ef60f141e595df13a5257e2f986610c8a299490281a12a3e267ca3f46b38d6600524a7c643075a07fc1f48f7924a648b444782af1c7a3b02359c2050ff2501486d86a986c60d6452d4015802a006c4a787f90d66269435481ff12be25f44f48a5129162b724bec2f32b0e272a4afce3d1099253e4d2983c8d671acc35d95070f764e1a354c3cb078e0f244e59507147d00564a7801506c6256a00ac01b0d5200524a7c01b002a0dbc354c3e50d661aec3fc93870f764df419b90da802b00541b786a8802b007c00a81790d520d341ac945112bd1aa632183ad129e250c3ef83eb14520f2c354977914f5253e1d688951092289cb5e894f024a) (q (ReplayFast.packedGroup 6 0x446a106c2b1041a446a197c7cd22550ac602580290562391c89580a1091e099a158c0a109c22872132c0812165093e849800f200505f61388fd88053012c9fd912b0f96012c9fd912b005242cc2d1856b04cd00a686c824f00964fec89586c3009209941588081218a09dc78c802902fa15ac9649555097a448436682ad10b24abc48789050e6e1a6c388417d84ca09dc78c80290562012c888817d212601440c5810310ae23aa0bec2010092043c96581a100e20ccc0be80230cd20cbc2b0936f0b690cbe02492c91d3a4b9a158c26505620bee04090c4856309dc17d8f1884cb099478c8081218a0ac417dc46510d10ac6127804b27f644ac158856b0f2a3362158c04b27f644ac133c7c92221099602581ab0131093e025824704ca436415890b304ce093c78c894f21890ac63738fd884cb091c025804904ca517485942ab9efe424a105d36f218904be123826b0919012e15590b305620cbc24b820b2006018c02582fb012900b6016812e85f70bec88d82b1065e4bf489582ab216609f43a4447da22211f450a432f85f6446c1589111055642cc197847d87ea0aea197c79322350aee3e4912a85630aac859820b20060bec88d8e8f1e320ac419790fb0576114423b84790b464ac488491110ac6134c2cf914e8577431478c911b0e4211f415d8703224d1c860508f18865f3c6405082fb2236119415890c500a609b482c82ab2166082c80182bb224e1d948908e611212040c43642bb80a6012c49681030d823e5489084e905764cc2158c2fb223609b482c82ab21660cbc89086c10562449c375872121f6119402a87110212040c484910910db3e5441094b727a24442390c20b20061c2c23e80a085630cbc89082fb22360aac859820b20064164924827121b20ac487d94b908fe285a158c26d08ca1bb4158802688fb11f49ad45bda24e1d8c897432f85f6446c15590b30142012c52491110f921f3c89590d904e251f2155c20b20060bec88d9059006609841558a3522421b7c1978905255e38944748f95054601142749330865f3c6488d8261065e16f487d432f8102431488d8261040e1c2c506886d0e1601b4100924928821c84147832f24f21d8c1664a359e320204862911b04c200cc10386cd10ba4abc41089050b7a43ec3858a0d297a45443759093224e49247169440941b11449ad45bd88ca2a22155c081218a446c130803f0b7a4abc4828a0d21f61bb415594bd21b2114413b966a941b01b4a3945bd84c2389447486cd1f2a0a8c89084e926c9082e17d911b0b7a42cc3638261041603f478c8483092643ec88484fd26ee4d12436d38f224d0aae37694bd08c20aaa105c5bd21660bec88d90590066163c04090c501f23e541058869a6de43ea105c03f0102431413082d922421b3442a88a309fa44244808d290dc6082a2dec6e7009603f478c85bd04e6087a2dec0fd1e321b9c06d82fb2236431416792a710d2229c43690fb09fa442424989010b7921b617d911b1636120c38182e510da43645068a1709063dfa506d0d9218a0bec88d905921260d1c0c283190f962cec89592fd036921b613e8f1e8f272854888458f81fa3c6217dc2fb2006163c884949b0b7b03e47ca458f85f61396080900285f70bec031858e85f70bec85984e50502163e78c820d841a0282272c2fb2166012ca2f448d9fb6436217dc081218a0bec884949b1f2a4e8c0818f1885f7020486282fb02123c6413d803f01290bee24c8a0c8417082c86c42aba2224bf4105c7cb225504ae0cf905881030aac875812b1e32020487d82fb200638e4893820b221238d488d803f090601a4103822311521e4c239911085f7082c0809108841704ac78c808121f60aac8758e3522361b1c1248947144a449c89082d1055a123480192a710c6219448692af10da4e7c366820b05f618fc01989be891b04ac78c808121f60aac8758e35007e120c0348207044659ac9ad82871152024c9fc86af0d4606ac2de842d0a6a1e7c9e142ab891a0aac884448d946a400c0958f19010243ec12484e5224e52e4228848d063a446ca328f9489cb28d4801812b1e32020487d82490dea139418e8f950072512488d848d0b1d139604090fb02563c64034845108d24aa488d42ab946a400c01b812b1e32020487d8249090e251c88d9127055623a442a92af01e6241435493c7212611b47bd911085570a8c15682ab22423e542729364946b020487d812b1e3201a4103822300b203e47ca8039020244242448947224e4aac88d88a91c32444247bc947224d08ae8848487045504ae47b812b223523de47b90eb0da6014c37784710d9624b40849121224e28a63b2910891ef014c04090fb049204ac88d86ef11ee4dd49539127200652e423e80a091ef00a443180f3255e28a471286cd08a223ae7ca82d9224108ae07e90028257020487d80fd2006121c050c1092211020604080a102563c6422f8459221243ac106d49b143904ae050845101021bdc0308249025643ac01b845308aa4424888935d21b2083443192af11ed0836114936729020b1c801909300c64f6c977412b81021b640508451007e10bc2a182490256442422d911125de4d7497e8495212643648959059006604340c2882e8257020403082490419028604080610492028478c88eb221204ac875820d944a526c8908f95041a) (ReplayFast.packedGroup 6 0x150c99c87cb259e444486c912f20b21a2c0d786088243009c88d86ef0415027e02c872080ab009c88d86ed005243ac02c8f1900b649b45ad854304da0ca488893d30dda015448189091146208470a8f9d0b020604302405b920a229440f802921d6016478c802722361b1413693c701fa449c80194b921f60ca402a86ed268a444421f8f9d221216040c086070d1644ba02cc02921d6009c88d86c507f201648628067025643ec376822b049e097450393c120b200d410788a5120a4d149e39109224e39a4924912f1f2a400c345805b013e10fc2c085ff0c0e150cada8415174e22840908cb2841f00a4875824f00b24314033825d27824164115802722361b1493692af259e44ac13190d903620fd4590820f2165098e013911b25d642cc01e947c84bb0164862812b21f608ac013911b0dda00a4875827321661b2c890827721b21f2c89593f324da4abc9a88e310c5612f42a182a326e5093e013911b00b24314888824f04ee2852127d11102b208ac013911b02560c6ca3c8a148457009c88d822b04830984859422b80b20836c5590c4825f0984097803d21650566013911b005243ac01c803b007a3e5482c90b30a923e7a095c20b00b3009c88d8255005243ac013911b0d8a0564890805921f6389c8938a29004e446c377802921d61b149a289030ace24547ca405980b204ac8014059805243ac013911b0d8a4c1c02c9109125a23da095c069010242cc01e8027223600a487586c52972449c49693c700ba2414849926d1ef644449b4812b0125056604090b3007a07fc013911b0dde00a487586c50e222414481926d01e63e847ca815921f63c7c13e90d9254e4e848019093001e4bbc82c88972221056601490eb004e446c37786c50e2224149368fa11f2a240c45180f300c24d0c9ea948701c6400a04bc6ef00524f4c875404b834e477a013c027218a09940258159041a3c6401490eb0db600f442d90fb0456444424f824120b2093c0d883f5012e1c7489580630df24b3c801937b224d093e1068f19045644441cd9093093e012c0ac8027218a43641a3831904a23302120c20d1e3208ac888849f02b206b404c422b845641643a88240845708ac37c9127041a3c640ac885b21f600f4025824f22121274b3590030ede4ed43bf9120849f08ac37c9127041a3c6442d90fb0096009c862802921d613ec98b88a524da104426284c72242625c7ca422b841a3c640ac885b21f600f40258027218a00a4875822b0ea20fd482c912b259e2264451931528aa1612115d0d9041a3c64115849d2212216c87d804b004e43148978767224e13ec1288480848343640ac94b1065d08ae0ac948c809705641068f19005243ac228804b2222115449a90fa82b3083478c8027091a4312025c451009642cc36d8159314243ea0acc027218a056486c820d1e32012c859803d08a200a4875845322121da4b3591272006140c1288027041a3c6486290d90736424c18c834719850566106935d1e31017e01490eb08261314263912100af26147ca404b85f6009e01490eb009609ec78c802708b211ac11590fa804f009c82c804b04ea42cc13d8f1904f2436410081031f2a017c40f92af00ae1c8202fc0fd316a093a02bc02921d6012c13a90b304f63c64015827921b2529c27b4027805243ac025827b1e3209e486c82752166091c120885d104203f4801802721f6121c390402788b2009a025c25d2166056402f80571e3200a4875804b20b200d407e9003090e43ec22c805510ae13da12ec0571e32040c7ca80432929090613180f482b3015c390405f80ae3c640259059031e060c86c92bf2125015e02b8f9500be03e4801405f80ae3e5401490eb28ee42cc36986ff009641649249127020e442424e876f2242132c4198911113e4d8c4cc912a80af00a4875947721661b4c03382410dfe5a9c1ed83170096416401c825d00ae492416b8e95289a501c04890fb08a2127c0ae91112126017c0ac425d893a39a202bd0030072019c884825d00ae4eb487d4057a126015c01490eb28ee42cc36986ff2d4e0c5c033804b20b210cc22981592222127c54b8269012d05662c2815884d351dc859804b20b21bfc86c81b504d2127c9b1912a84bb00e401490eb28ee42cc37f96a700ce012c82c92bf21b20aa487d84532856069c888825d28dd09a601490eb08a60974418404b809616041068f1912a60a9488889730b09083610680a08097012c106c773225d012e02580a11e32019c01d81ab0121012e10690030096163a106c04b1e32436401490eb24922b8489382692166042488484870ede43ec890845900aa1bcc3a690ad087d012e4b9806704821bfcb5383db28ee42cc01d90d9040200a487583450602008c0258451093a4424080900301463e5412e831c809700eca034029841a3c64014911b00964e8c862404b8562012c014911b092a44441068f19093213f42bf85850b76424c04090b30ea2436412887a489fb00a488d820d1e321236140826480531234859820d1e3200a42499109092e444422882b121f61bb402585611206228c9e784fd2126400c04090c50402003c4e58f948ac31234859820d1e3200a424991090562507c87d448d8052083478c804b091a44ac2b98e471c5e52c48fd808f02851236014820d1e32125c13342b1841a3c6471a84830052)))) (q (q (ReplayFast.packedGroup 6 0x17c42e088d30aaa182c280863b15cd15562fb85f10aaa197c32e8ade8aab234c2e081bf0a022b9c28cc3f907fe0ff43ca8503a9ea2382280c3ff07f605442ca44ff8cd2547a27ec07b06ca067227dc5550c1a155a27bc2130e320a3a272c25503ed131e2f28b64898b0a541ca8301057e48ec021802289831934100857c893f0d8c3b0449581c2079c9409504891b0ff41ff882489130f6c9f64485883217ec325813929320564a0185390a6e082c06182b30e2612aa240c64b2cbe482c08e89412d6e500a23ec5d92a162b444a08611117628c2209c4af03d6213442888b510562054266810b08b2141a208c35906be0d4c5a543f5a192434422b90ca87370ebca529690867b01bc90743338cca098c0f9432f85be028cb2c432989be44d218ec1c114f218b218dc023027e051406097ec85f70f040ef42cd859a0bec57e812d16dd0bee092812917f10b365ec8b4d024e3682162c03900c64c840ff96ae85774dd44358832800b0014166400f800a003a15cc0050add0ace0029176856300148f142ab800a4e32154c005240d0a9600291d884e70014523426f800a43d2135c00504dd09a600290e684cf00148724265800a4be2131c005217d097600282c484ab001485c424f800a4292121c005213509060028ec684570014838421d800a1d52107c005209508360028fd48277001409d420b800a3f22100c0051e4907fe0028eb682fb001447a4177800a1af2011c0050045056614286272e1504be30c81f2825714ac34a40a18c6a178432b851902ed00562ae8604800b00140508015307d0486324959e822b199476985f90ee651fa088c6450c0900161518004817f1cacb3640a1aa1e02fa04fc6450a5617dc34640978c6a29ca040c6352a1a542a03ac52300bf178433d405b8cca2694af640598bf2014a02ac7f92259014e3fc917e80a314d42f585b8805748e4023857a805317c49ab4027851a00f414340038056009c88d802921d6000c2388f1908ae43ec034846d22221144097402b804e446c01490eb000611c478c84692212115c87d8947224e11440908069005642cc028886310ca243448c912f0ee244844198f951cd209cc86282d11ca90146013911b005243ac00184711e3211a4884845721f600ac859894708da444422880510b52424c354820c80a3009c88d802921d6000c2388f1908ae43ec22893f8805700ac86c800308a200a487580272236115c87d812108e23c64034846d22224dbc86293b120b24bac42a80f329020aaa015c027223600a4875800308e23c6422b90fb00d211b4888845103625abc7ca94d921660204862870b01f24d6c801400380063c640508053218a01640018f19005243ac015805101fa400c0368027223624149368eab097a4abc1008e8f00aa3e843a68f952166028c98e804301de0f8485c932101a60b5c1e083a5022a044402bce7b03e501562888053218a000c78c802921d600ac02880fd200601b4013911b120a49b47558b5b1206228c10080550d8a3a348908765224e1bac02b90fb090a44449b4905902063e5498e800f00e9015e31c8e6d1c2a140427f85310206525a028c05122220164013911b005243ac0018f1900aa1b1438886ed21f61214050405180b2009c88d802921d64f1c8938053218a000c78c805722421f3c86c805b009e014480190930666510202dc02722361f2489587cf21b2014c86280031e32016401490eb1136416402d90b30dca05f202dc02b055a215c2ef941480af009c014800300aa17043b284aa80a700a487580031e32016402a802722361b1474780530212020449691092166449c0ff805721f61214888889b0f9241648958e2f0dca016c7309121225e451415c82b30fd60cf202dc0031e3200a4875802722360424884805500ae43ec2429111010242cc0ff805300b2240c48480f310424a9c7ce8103200628447ca405780063c64013911b0dde00a4875805900aa3a342198329094e015c4818fa711aa03cc451909321b24a9c70a81a924d2400a02bc0272236016404b400380aa009c88d8003218a020485980572212126c23e405780b6448400190c5010242cc013911b0dde016401490eb0ace015a02dc0272236000c86286ef00b2015401490eb0d8a1c449f089051206400c93680631f423e54a4380a321f61224884942f00024e6c70d400380b20154013911b005243ac00186ed21f6122424591092222056402d9121098a13048598273043e1b9415d405b804e446c00186eb0b79000e01490eb00b2009c88d80030d8a1c4402d91090ace3e54482926d00be42cca2484e480b700a4875802722361b14482926d082a150c48188a300aa126c244911121f64da49e790592126067c559810f10be42ca001c027223600a48758031006a00dc7ca9059216609cca58821d22564484001874880b3016c02c8f1880b7009c136911a80b3009c88d824100b2448412386e1007a087a02cc247004e446c01490eb04da0954130826b1e32431485990d900063e5407c891d20064924893400387ea44ac02a802722363a3c9598243224e000c87d848b04cd000e013911b00aa000c884849b04cd000e013911b0052000c875405580aa43ec01490eb004e446c02d926d013e44ac02c8f1916b6150c07e900330464d6a04fc09f004e446c02c8f19005243ac02d926d16b6) (q (ReplayFast.packedGroup 6 0x2b9c4ba868f103e27c23a4c54f00521d243fe83f10c0a45fa3a4c7fd22fe19249dd86bd8cfe1924a0694c703824b444ff855c8a9f1af42f985eb0b8221bc44d854f0e922b2c4b5847b115a226646485568e93153c44d87490d7a17cc2f585c107f20ff444c897508f622b445a88a51362531c057863f099922961fc83fd0172190426648998d7a170431c8899119a155a44cc54f11361d2435e85f30b820fe41fe88af117211ec26680af0172531c4a5454f913621bc3a486bd0be617ac2e0802907f20ff45588967157218e42a785571342233444c94c6913700a4437889b114a2ac244dc86f0a3e146c562486f8c8e1d2433087ff0a521a4a2abc3f907fe155a3a4c52500522a543a4851b15411d262928aa10a4a1d244ee86bd26fe16ac20347498a4a1d244d28a448e930f443a4456387fe0fec1fe80e10cbe158a35ec525005221bc54a889b13ba55e43fc8a9b22fe4b7431f851f0d79226e292802910de2a541fd8a930612258c2f390f090df198444d87fd10dd226e1fc8029113612f445587fd222643b4a7092c10856447401f84791e3522ae44d8029134219bca878a1e914b145c55a46bd8a8a26ac35e89948a8b0fe41fe8544914712d40bb46bd879e1af244dc7fd11352286b5e86432851226e330802907f2444c876869129c21a5426e842925922b2c371905b0a9644b244cc8b9015e1332436c1bd13551bfe1ff83fb0dfd1496abc8525134a0bcc526486b93f62582184d42329720c22434c9f92b69217e32d8ab480a3198402848338276008c2118576903f2b9c56c851b0cb60ffc1fd83fd0ba611ec455927111a2141cb4f85948e9b111c22486a3000e10b2315c42d12b5149633187f92b4e00a4419862b0a4a014a365c7f9088e540c40f462b8e9a18ac365851f12fe1af44d548338cc61fe4ad385250052244c31586cb106518ae55a862b134121663fc953490af16dc3bfc70726b51d861fc83ff2a161e6c97f46bd81c21af23a6c3c907962732292c7610bf21fe429284bd00521d323b0c77f00521d844b386cb129520f63d485928ec3198c3fc95a70efe1d84419c2f313111d8629285c110661d843fc802907f6215c41e90fc90af00a436589e0907b4a84203483380521b2c55e4831891a52ba365c51f0d95207e3ab89e68fd70f949bf95d500b511ee1fc83fb00fa11ea3bfc525097a1dfc3d2c7f90c92070433180290f4a1d5c22387eb0ad61564add93aa8fd70fe41fd91928f4b19240e0866313ce1fd41c983df23e6077cb8790f70ab91dfe33185c10ff2569c2aa82f314ad14962e085f30bd614942aa89748a4b17ac2e080290efe1e9436585250a3e2ae23d2c55513611dfe2e085eb097a1dfc01483f907f60dbc3d2807d0a3e11ec458883d2b465a6a3d2c55515711dfe2f5864903821fe401483f907f652b43d294a90efd1e963fc83f907f6279c2d391928f271a9425d477f8b3e464a3a6c3f907f643f43a690ec8ec3197428083f730cd1d561f282a88e9b280c215474981ca1af2390c14f03d11c7622783fb21f900a629580288e17107caf846b782ea1ee4be9462b8a2e1b2a2d4c799150514961fc83ff0c7a049c90e96c6805314942e085f70b5200a42aa95ad136116a62fe85f70b8200a42aa871c8a4b00a42d486b70a4a4fc41f295df12964d644d885df0aa9149633085250c5625fa35bcffd0b52149435b83e52bbe1c2c38ec9752e5229da385d77b2d9e257235bc9f12ef627522d4c0290a4a16a44f98ffd0e4116a633285a90f4e1c722d4c66500521adca3f8ae71d0a1554b6789430b522254a8389fb151d1ade01487490d6e1c2cb3d884912863a149198a768e171c2c56547498cca1e9a240c41909021e3ca3198930e56630496f471d8052149438e93f113e61c8638589f08e3b26dc4d8870b8b8e155237fc48d11a61652379d56b0e6a1b9e49f88b909a115863c787e10e56518a014c52b0052242a2a7c64307f20ffc2b040298a56153c014899b07f20ffc2e085f70bfa2a944b1863d0ac100a6292852b0a9e277432493f1005217042fb85fd15522a944b1854714c5153e331852507f20ffc1fd87fd23ae1ea437393bb0f4e1a543178649136217042f8897f136e473c0a5859911a21e54463854e8dcf475c3d487fd0cc614949dd87a70d2a191c2e085f10de6052c9bf89f113ca1b9cc5788ce8de70ffc1fd86f30dce2b2c573859911a61be642096be8de70ffc1fd88c7119e234442485992d7e2b3a373c64307f20ffc3ca854e8dcb23242a845618f2a158476146db8ffe548a366c6650c921a4a365c3f907fa59ec3208aba8d7b0fec1fe865f253207aa354d17f13551a3632e81bf07fe0ff42e492d30d1907a60df83ff07fa185c42981e88d370dbcc22468f837e0ffc1fe865d0baa2094346c8d30a0118ae324868e8b7b0dbcc0e45258a4a268a2d4c9770b8e25d22c7c8892dc515fe32392868ae70ebc0df83ff07fa22244468937144e1f34b48456f8f7216ea2b3c4b70275158ea6488de8ac353d4421455587f20ffc3ca863b25fe3a12292c1bf0b8217c42fb85fd0a4a25dc4ba85198cba18ec28c45258be217dc2aa88c90ac2170432e850111b6214cc3385630c5e159c552863f0a4a2b2a2b3c1bf07fe0ff496945258a4a4eea2b1c65d037e12322b0c5c107f20ffc57385578f2a18ec2a745558bee) (ReplayFast.packedGroup 6 0xa41fc83fd314a02bc00b8ad5061e1b94266430f805249742a88aea802f11fcc52925d0de615143798017061e1474562430f8caa0ffc1fe8525061e2792292d40d0c320fec1fe852507ae07d40a580db1c9e2b1200bc655002e62922a2c655015e0fe41ff83fb07fa2b2c29084cd116623444448595037e052c2a246e58a2e2b8a23fc13900521b9409c81370de60fe41ff83fb07fa1954a1f8e7f1cea11fc73c46e58dca2baa187c1bf061d005e29083f907fa02bc00b46f3805218d431f8ad48dcb1d24540468d87f20ff44e386f313c9154645b88cb0aad11fe23f842a8a0709bc28186550aa218960df86248aa31544164925d0d1a277417b89c68d1b5f3434695b48aa31b94327855113e247ecbe68a2f05ee2a94346925e8aa3140c37286350caa193c1fc83ff07f60ff48fd97cd0f361d2453189d5281a497c08e80c30aa229c23cdc6350ec20bdc50945518aa2097428e88c7281649c406d85068dcb140c0df86550c4b0ff41ff8635287d140e01486e50c4a27d40df879b15d6140c540479b805249741648aad05ee28da312c6e500525f343128a808e9318ec3b0462580520ffc1fd866b07ca4dfc134814b2c9e1654ada88d30c4a2baa372c0290cb62b8a281c3f907fe0ff431d879b0a051a36061825d26fd09be137802912f218d401489790caa0ffc1fd868d0f523ebc93188f1005219dc4bc468d8b021e944b086e5029605ec1f2868c8dcb00a44bc865507fe0fec3a4859502ae1b923d2c02912f219541ef868d07e218044a8474987fe0ff44698825037e1b969bf89508d1b00a44bc865507fe0fec1fe85950dfe235c0df881512a219acab481f50e8a036c287896e8c030ffc1fe81bf287d09be300815104de0fc44bf454f87162222280c63508f70ebc346426f8c020544280865508f6160413786e507f20ffc1fe8635075e50fc346854f1cea39fc0c2856b1cc51b960a5937f13b91aa631a90a124a11a361ff83fd00360e3ca1f426f877e05440a5826f23e619342a2c52513e109be0a5815104de0efc09e804113e2077c1eb812e84df04740a58151077e054c32a826f281627c44ec864d265a497c4ea80af0a8a2794061802315da0ffc1fd88ed11e2234441c8faf09fa1ea44e083732b7d15161fc83fd0c66148400bc677002e1332137c3fb07fa036c346826f15b214742a2867a8d1b004c037814507f20fec86e856b21e118f639a84d08c0314041fd83ff0caa165493188f115d9140623d8029137a2bac30089f50cba054428088db10a6079c0708ae28c0300a433583e505520f0451b856305ee2ab22e2c201275516661798a588b271d6cbc74563877e0f5c154454f80520fe41fd8e7f1cf2153c73a452587ae04bca06447b8d1a00a4292847b13e9153e23f86008a8b22f428345258a4a4e1c1fd937f089e43f2292c7fb0a3211ee32a847b227114660148555155911ee44c88ee87e3052c9bf40298a3211ec2a1854f0052158c29289b707e21662292c5c50a4a146423d85430a9e00a496891d70e8a1ea42c985450c7a0fc61f886048c7b146496887450a4a17148eb87a90b26158c4d545458ac6151435445c58ac6151423d80290b8216642e2917f134116662b185450a9e45fc4db456388f6153c0148563157a176c2b1874908f618f41fc83ff0dca16623a4c47b0a9e04b453e45998b32158c2a7851925a21d1429288bf15be0fec1fe85090cbe036ca1189f28b33158c2a7851925a21d140de852508f60ffc1fd83fd25a622fc2828ade8ac7158c2cc865d08f618f40de87490a3116662e3847a8ac711ec014856313c2171c2cc456388f6149428c85c50ac6166628c929301b611ec1fd852507fa473c0a58e4f0c7a0fe41ff91d70f52166446988c90aa204b45384563a5a2475c3a287a90b2627aa2a2c7fd0a31149628c85110a4a18bc9dd45258a321ff42a780290a4a2af428886950b8214648eb93bb0f5219244d081bd10be20c2292c5110a324eec32486470a4a144434a85c10a3215142b1865b0e93475c3d488308ac7191c28f8ac48a8b153c567851315bd14960de89a70a2621b228cc52508f600a42a183fb0a3206fc4ee830914c61e6c3d08ecc8a3311ec31d85250a9e2aa40148a950b8a14644ee937f0296151437f451988f6153c2928aa900522a542e285188a8b196c550447b8a4a11ec2a7854513362a942b195790f49158e23d85250a8a014c4cd45458a4a11ec55081bd0a4a11ec0148a950a3615144ee86430ac51516292802908f62a5428d854f1552196c1ff83fb07fa4dfca11814b01b6141c46092630ba2165223dc749103e19142a783ff07f60ff433192d123ae1ff43a287a90d261a4428885c10bf211ec0df886f0a8a197c2c98505136e22fc321882490df06fc4bb894b0cba190c41845458ffa191433186930d2217042fc847b0a9e2b7c4d586430d1d11ee288854f08f626dc32195790a8a2b3a23dc51123ae1ea496887450b2611ec4b7459387fe0fec1fe865b0a0a57842c9447ba3ae1ea44f5802907fe0fec8e7814b0b32235c4578ab50a2211ea418c3ff07f620c240fd1d70f521d244d8864307b206f440f8a7700522ae42a78ae707fe0fec3d085d10f2e21bc4f8865d106121be2a78ae700522ae42e8866307f60c24a8391bb151a59d41a99170903f1d244d8864307b2198c0148ab90a9e))) (q (ReplayFast.packedGroup 6 0x7c601481f10f2e2a020f8c0172cae07c2137c12506d2488a0f8c029002e190c9c18a8083d30f2cc0e401783d200a4540802903d207c4575863b002e171c57785df12f22a4c4fa81bf07fe0ff42a841f183d200a44de801703e22bbc2ea897924ba2ab41c58ad50de656d494280af04dd0e2e01481e9137a005c0f88aef0baa25e42e88485158107c601481e9137a19340e080170b8214d4333862d03e24d4c9ef86e30f3e4cf435795cf0b6a05a4952802903d226f40f8935324ba2ab42df898d15221e3c09c864d2ca21a620f8c1e90052199c4de81c10c9a14d431680170b8207c44fa838b0f72573c571814b0cbe18f455683cb0b7e0ebc720463d87160fe63fd92dc871700a40f481f113ea06fc00b89790bce2b0433389bd0382193429a862d0b822a441e7814f06be0e2c1df83d907f2047454082ff0f2e0ed418a887110f222149db82910f520e94ae785b5088a4a2a1fcc1e900524c944de438b83d200a44bc8a9106be005c2f38ac1137a193455683f9071659443c7869887f300a40f4897903e227d4548835f029e005c2f38ac10cce26f40e0864d0a6a18b42e083f907f60dfc31e8201088a432a31ec667002212e4944936b212e107415841f183d200a400b89790bce2b0433389bd0382193429a862d0c7a149400480ab03e11a66379839a8c7b199c972454f81125d2c04180228a3319a410681f683d318d40f489ab0a3a07a432b863d002e0ffc1fe867911da23e493888950a321d142eb85cd136226dc4c68667132a3abc4cd854f31311a361d498988c7b07a400b85e51295180606180c9004514963268173041a080438541e9802e0fe41fe863503d211fc32685e512ba14942f085cd24a24eac8f9896712ee24fc05783c12ca222e44ab863d12d5149623f86350b820ffc1fe895d0bc21734928896712ee24dc3008951037e60a223fc5e508fd13463cb839a83d3005c34c85250f1e07a431a83f907fa1e8494281dd2b6a0e9c05787df127e22e426888e70e6a28aa292c1e90c6a0ffc1fe85cd0a4a29dc34692510f2e2a4c4a08e8913e219644434525a50a4974ada9353015e2aa451987350a491a662eb801683d307a434c46e78cb21b9632b89ea8d331a3454986990cb21a7e2eb89f08d332a4c31a83ff07fa175c53b89f10d324942346c5cd0d3d07a692e95b503d22a6c4fc8aa90b96121454a41e983ba0e9c09c86350b820ffc1fe868d037e19641e581e91112052c446913103691a36ada80af03ba0e4c94286350dca577c434868c8a8b19542a246e583ba0e4cada86e52f9a030c2e689f30cd609740f946e58b9a2b3a242c52709091a7e2eb8ae68d3b0d3c1cd4699837e554a312c6b913c918063348535026a04f40f89437041a008c22284fe83e319a429a864d038207c48b193cb041911fe2eb89748717193429a847e84df149439a8a36802f0e2c00b826e8b7f00a41b18a808b33199c29a83e5041a55a40fb97d30a1f16fc2f694b888ff17b42bc426f805209bc57786350a1e2aa423f89f30cd6158c573876114f9155e32b8e328a1f00a4577855714f914061af83c7003509be287847f0cce143c1fd850104de27741ec87fb2b4e1fcc4f589cd01e2038c81d85a7205509be31a859924a209bc4a088bb0ff6025c550459984de1fec531426f87f609bc9bf45018cce143c2ab850106b20dbc52e89d524122572280c5550a02195c2cc888f1126480c45d8f910cf61e3c2908523158a2b64b818ab48b330ebc333989905e616643dc8a868b33257c52945578c6a1a7c34e86990f2e46541b1925107361ebc49e894111ca204c45d89070fb219ec17c85230e21143e01486670aae2ab41d785990c162b8c31289f515021e5c1b1850f31320bcc3008a908ce71ee44af450f80520fec1fe888d112249c440987d30f5255a43a2875b0a1e038c52c46258052155c2cc8ae30c162ab41d786248c031ee43004625879600a407081eb150247f41b193e48b3300a42ab8aad075e16644fa83cb15020d8c91792508c03257c52c45998aae199c1f28029155a2a048ca87a90fee16563ad85988aaf199c01483fb07fa0f643fd95a71d5e4b745718a590e8a2a441e680e30b2a18045758557118e49c428785090cbe145c4fa8ad52c9e4982300c029286249744fa89790cbe1c822cac02907f60ff4305863b0a1e2bac462943124ba214c4fa92d912f1154692889371112197c57145458cae2b7a28cc3fb07fa195c28245038cb218021c5c029137a0e2c4bf847f8cb218921c5c9ab005226f432b8aed002e26dc1f28029137a577c4a586570716266c1fd83fd11da23e493888950a061d1428780db2d9611fa281c6672d1e11fe71b899488f70ebcc4c438b802e26dc1fd937f061f1fec137d3870b5616cc8de401780520ffc1fd8017137a1954137847b12fe4dfc0a58595061e234c1c592030fbe1e5c4c7447b802e06fc1378029137a19541ff83fd111224dc928898e861f005c1378029137a195437f426f802e00a431a89bc802f09bc281847f002e0c3c32a86f307f20ff423d8a9b0a4219cc96a88ef143222d41e09599099911ee32a83ff07f62bb423d88ed11de23449018faf0f823e42187c01708fe1bcc0148ad500522ab428c8aeb0c9a0c3c2928735250a28da292c3f907fa1b9cbe4430f805202bc05d81e1078228da00bc47f0de6) (q (ReplayFast.packedGroup 6 0x1f0626f87c10c6a2df432b851d0cf223bc901925116a91f061ff87c08f9b1064303985e8f8319ac0e187fb1d5e1d4c9c387450eae1ea43d787c10f4a35423e0c3bb0f825b3cb948db51b62195c28e80e3012e2adc47688ef1b5649c442087410c96142c73884ad015e099421084f48f835ca41768d0a8f5f2f843d2c5e506d224aa3a4c2f119cd1c769288d0a8e1749446d844df89be1c2c5c28df1191236e41e589ed111a47f4ac38e0a8e17137c385871d0e9218d4c4d8b7d0eb618d43d2960d01b61794ae647a58c6a626c17b8d3c8e93137c385871d0e92196431a87610cf11c8639086350ec323bc90192511b311c766378b150ec21e6c38e86350cf223e417c8895184238dc2c98c628ec31d84637479b8cae320a3b0c2f7186915862b087de8e9314746f4471d8a3a320a385c70b0c6a1c746b4895523fa23b4390c0971bd11c76c4d82f31af91c2e63782f3188d1bfe53786f381f2041cc0c468785ee609226fc4df170a32246dc868707aa1d6c3fd8eaf30f24ee404d86530f520e5c28182e3066a375234cd7371b711a1e343950f1a851a1e1768d8289bf1a641ea875b2a1e1fecc3c93b901360e5ca9982e32e36208c9f38335103a09e4b0598352e1e58043ba874309be149c3038b7121561a1c886913d13963e32373c5e52bb91b969288be08d7b53fc62b4699aa1e1a645a2869f85da2cd234cd58301e2543c34c950f0d3e0bb45e88d7d1aa202dc28e80e11ece3cec7fb80d50a4e35ba34fcbc119f6342c4aa930d2be91a6662382ed18691a3e9288cba8c7b18d40108af08c4b49446a846178c2e33ec17a8caa8c2f0bb41788c98847b177c3ca94d329f101c6ac9823d00e2502a2dfd43507491666a7794c70c92070433192d123ae1ff49dd917f13fe1af4ac5862c86671924a6291f300820f7419980a325b515ce11584c48aab2134427880910fa5f0a281d69d25b11326c018940891b191c2948e9e88ff0dbc00d43ff8ff650c210cc63504310ff6a7d92671df50fee92188ee87e30f8c14a83a5052a0f8c3ad8e5d249a5c6c3c58709045648ea187c88d11da24dc1f48aed0f9a3e4210cd56b24ce1ae2015c21929aa00aa0a4c7ff316500a62119714802f00a41ff85cd002e2b7c0a480db09190526a118148802f0ffc2e0814908fe1adc01485e507ca0c3c00b863707f60ff4264865707e24a0c33c80db11f24b8444a886b12c50fc601484c90cae05241f285152bbe11fc1ff80290bca0fc44b544c980520ffc2f2814907ca577c4b7448d8052005c1fd83fd0a0511fe01483ff02920f9423f444f8e0e113a1ffc017005218dc0de83ff07fa50fc0a4830f002e00a431b8657091a2a841dd855515b21324543989906b20f1c4478893283a0e6c9168841240622ec395878f015e5af433d811d0a225a645629715239a108421184b5096e151615885988a07147494144c9abd605221f8c017005218dc0de83ff07fa50fc2e083f0891b151401443f1802e0eec0148637037a0ffc1fe888907e220fc4768937023a39c433c920b0fc202bc288878f0e5655220a4c1490052123426485cd13e513262468149061e2774014801709921a7c2f289fb12a226344ec44c98292005c0148637037a0ffc1fe889513d6195c30b448d802e05240148637037a0ffc1fe86e5287d0c3e1878017005218dc0de83ff07fa1234a1f86550cae132476b8ade899300a400b863707fe0ff40de848d0dce50fa246c30f0292005c0148637037a17042648ed70d3e14d42f089e113d6195c1f8848d023a23bcb858624899313241ec814913e619acabb84c9029227cc1ec866b03e61fec38e44c98b9a00a2187c017005218dc0de830f0cae12344778096861f0c3c01485e512dd0c3e01480170c6e0ffc1fe81bd287e195c0a489eb0052005c31b83ff07fa06f4a1f865707b2195432983fb15be0c3c0f94149802e00a431b85030052196400b8637037a0ffc1fe84c90776185c443848d10a621244a088ef03a2482c3f08679015e5a640a4872b0ae614445658aa52aae1fec56c95a725ae295a264c017037a0ff41ff80290c6e196444389410b7e557c26445bf8052196408e83f08993005c1dd8017037a0ff41ff80290c6e196444389412a42005c01486370cb20ff41ff81bd0c2e21240e880af0b82617c24688ef0cf214444438941239a396c00b80290c6e19641fe83ff037a185c42481d1091a23bc33c84c9002e00a431b865907fa0ffc0de8887128248cc5364573802e00a431b86590ae51676333839307320014afd87f48b2b1b8c21445518e2e1df223fd5df08fd113e93c844f0a1f01bc9ff43f1802e06f41ff83fd11410e2e1d681570cba39020f8d5690a6a19ac9ff850f0b7100a601481f1155a0e2c01480171502190c1b1879705f20bcc17b839b1412296451b978f15210e2e01481f10b2a2ab20f8c0170c8600a40f88aef0aa225e434789f515c6196c1f8838a8aa300a40f88aef0b3a1544548459d805207c4577964d13ea0ff41ff8017037a190c32e8825109a222441f83750052571ca458a37248229621c5c0170c860ff41ff81bd111224dc1dd838b0dfe1efc3ef45518f5a15444fa865d02ae0e2a2a8c02926fe2b8c0a5865b0717005c32181bd07fe0fec1fe859c83e300a40f889791dae27d400b8643037a0ffc1fe8ae30cbe222449b92511501) (ReplayFast.packedGroup 6 0x140639082f907c21d6c926822311420e54335895f0f5214046dc8ced06465eb46ea450187c21d6c9268223052a162407388a1072a19ac4af87a92d0618d437285010e161d0429f868f121e339a29fc29507c25eb4bb887bb270a0974b33853f11c63afa385cdab19c20c8cbd68dc88a0318d4b3d85010e151b9631a8c090dca243e9338a728e431c846f848d399f60bcc692488791a60bcc5e88d830c86221a469cbf11be237a431a8a7311de480c9198d988a031404b5f471d854a243c38e82f711a637a238ec2a5121e241438e83af1a8634f431a8a7311f22254482866b2412626468c405782b604c402b471d9be21c74692490f854a1a1c48782f305f233ec4868caa921f1a1c1528d691a4a0bc4668890d87820f94335942326fe5bdc90495ed2d66056c0ec8921015209cc0d0819f14d60a32483c3b303a1241646a826891fb17e4ac748f7807e06e247ad35f263923ae395967091d317f42bf48e7884615ea472c5f928fd238e3cb87951b69238683f8daa91bf08acb8d923a91b722ec539454f8e32153cb0348d587825f92350c6a1273d234e4458de3119f5f34134471d9bd2147432b92851b3237b4c1880808d3f18d4ba488cf0cf223bc42092030c6a1a7ca30871c8e1721244a1870a919f194c466c7fb2b4d1e6e32c879a91835624316469f8c6a2e6c78e86e48b33166434f4021804229ca3b0c6351bd2195c3b086b8916f29cc94096fc916718d433c88afa4ce55aa368c0f10da2401244dc5fb090120661de95589017480c9198c56900b52cc27a46d18da2311c0718c8290030ee41fe44058cb220644aa42a5880a03ac15282f3134a2d123f5c07d0a36042a3d3c52b0f4d1d260e083c12c5653041d24405880a2694075440581d655e420247378e6e1a8648786a0802f005c42a46db849e4e1a202c0eb080a0a9200bc01710011a8600b88e28d3f005c3504625802e23f22ccc0171015137e00b8804880b101417b889a880b101426f84ed85e635da26fc6432cf621244a182f30c49101626f82f309da0ebc6238d7d2b0e0dbc20244df85e6137c5e844ed87960f24623433387820cca152c0eb134a0a945b480eb168a13b42468b1501be0f442cc8b010a521ffc4c08b7d01e2561c426884128c21d2459a44ed968a16645808b7709da2c541eb86db0d3d13b61dd83d12d0e2df2152c2a50fd613b4abc80ea8e9340cc1de87412ab21df49ae81091ded13b607584ed134a1d246bb88af18fa190c70092d7109a21049c18daa915f1ffc1eb952305da34da3a4c8b72d7e211445c882b107e49c48fe80b90ffe0eec32192d10e8a22bc36888b3118235f43a482ed2ec20ef469e48c18cbe2ada3a4c7491af922be6238c8301c6145c25782f1021614242668c2100ee01f42198409115e31da45bc0b90ffe0f5ca9180d507ae1ffca9191cf25a2475c02d81cd089e4ca4aea8f8b1f123e0c18b83370a2e147c9cc83711f0922ce36888b30cbe35f46e783d128d522ceb3092d91ab922c632f80e1156d13b607584ed134a12345cd8c0901c214a43ff8bd101e24b5c819884d109e146c33191d71302480c4098bfb0f52170404f8c0d0f2a53ec3e983a7069a5562276c0eb180622c45cd92d1134a1d145e886d109da3022458c7ff07ae548c604888b17811fae15280eb17e222c43f596bf107e47f445989a51ad122ce63792d71bd122c65f889a5080e35a42278de90fd6038c32196bf0172145c2578845105622e4178810b099a334403b807d08123774457c52b1d910a96075859905491b4606f80e11af90e461c8810a854b03ac4d280eb0da20a946378d6901e237a496b884d2406037c29486630ff240cc28d8ddd013e37b431d879530da349406688ad820e3dda368c0eb134a0a940758c6f1ad2037c6f186d101e237a428b87f920651b466f18d6905da349463780df0a2214ac6ee80f11bd201f496b865f095e22b442882f11d8a205433187f919a2142c77b8e570da2024c11a96a4915b37746f18ded0bba102c45288aba95a4b2494a48a5a1da1a2c87042a581d6269407582a51ad20a9426f82ed1a491faeabc8de28f83441c2b287a089bf0f0419987ea81d7137c3e080eb170a37c46dc88ab114a30443218125137d22966f888a505ee350a455c0eb0f8237c41798d829133190c9c1486f8e820334b2040eb81d6137c43782f71132229431a866b12be60143d491951a1522961e088a1852a0f840e1866b12be1d6cb4183a5249a1e2c19c87ba91370bcc67d48998c6a0bcc443cd7d012e23bc901862490df1f04390486d879a4eda42fc0cd2d111ebe057840909991406461809681d703ac5808b7d012e23bc901923316a903ae31a87c109be217c33583e526fe1ebc1dd80eb12be1d6c92688ff067e0dfc43797b11b62363432b85e50a0103ae436863501d6025c47788412bea0bcc6a840eb9afa36c41e480ea90df5ca46cc486d9bd2025c47788412bea36623d7c66b17e20bcc5e8895f0f521eba42fd37f0296217c43695db05ee37a2436c6351a4a601469e836f012e23bc478884110726144435c1030335217e5f882f717811f0626f87c1170a0ffcba48c111b06190c1dd8db927060494421887505da350c1de9559069a1e5c18a82ff1baa0bc41b98cec90631e8488747c189be5d243e0424181d2090240fc51d0a42380240ec52125a9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1964c0b431b81be03846bd42d5828a0b261bf90cc825f1c9c05584ba808f199c1e080470c9a3b1409782c90bde4f7c09c9353132a10740f080c1125a4cf49b54145931203da097c0470c9a04bc17d80c107824cb476291f3063647ec0e086670a6a18b425d94a90d6a1a9414c968f060e1e7c1d283e301e205142e08575085a11142db85b526521fa486389d9200a44a416a898913d905161bf866d028a262486785ed131e25720a2c94f0cf623b447791fd2406278431a89e4825f0f043338755008d03de20880f6808f0f0402391fb025e2a4c46f863501e205144ee8a730e9219e429089628e9319643a441458f4218d4333894b12de26c44a7814501c240c4b4789678ed64b723a4c5d7190105164a5896f24422782097c635008e601c4e08047300e1d244e389a707ca011cc0386350b82199c1e081c112ce195c28e8a7311da49c44f589cb052a48ec2c480c7028a036c12a812f0a7a5bb42db84ad30ed272e4b382f90a3a1e844e5832f22f1272e33387730ed65a3c4e5956893d757ac1bf49c7808e601cb3792dd01b24e1c4b3874912420dfc3a9851d22fa0ac43b497a505f2271a4e0d8213136259a023c3c1008e237c8fd89eb0c6a27044eec8ed11de47f490189f305e627724f9c95531363a146bd49f191da23bc8fe920312aa27924f6cd5506a6351a4f5c635138223b447791fd240627944aa95971a8d27969288c4c93c325546b296fd1aa92626208898893bb3a1462249d9a5ba27561bf90da938319ec33b8a730a42196463d49b7a19a02b60808ff0808f02b43a4804693130dbc1b18b488e932a4c1b7836316a227045a9432f8f2e1e541798d4e808f57ac023416f87420cbc1614047815a1e84549837f0e9255a49c3876b0ece011c4db971d22f5011e9c395690ed6199c4af8a930c9e0334b158047131205bc9ff474995261ea43a48635136e19ec47788f111f2480c40988950fa6273692883af0f2a62646c549cb934e0f943338921138e5e9414682b12b920a6439484b901de5e6a4e3c2f3163232a423e8c9c8e931ec454983e5019a58ac017874913120a5c9ff85190b5600ec79c49c1875e26f632b83fc936f14742908dff1b8a44145ba40ad9526199c1e080ad069a104407b968f0f725b2cb2e8175068e0e8419789a7058503de5ac83691b0902b64d887a1015a05149bf40ad934e2a4c4db83e5078248ec056962b129e19ec47888130fa61ea4ab4876b22f20b0c160837f070a0e8413897c0815b2a4c4c493ff2d9602b41bf803b1f6a405407b8f3c936f4b741bf918893631e5c3ca8d9693575dccb3c87d2934f0f9439d873f056200144d0c7632ad1266e1af8cbe932b26549ef49998c3651ea4cad53926a520164ca80228aa754a440244ef820203e47e644e589de3a0c27944038f2a154a106d5c51326100c8c541458182083207dc3e109c9011e1e081e1028a011c01d8957131203ea23ec12908f9262640597a11311265672c93f4931f148c28e85211be502b60b9816f1cb202b2106c0c7041902b60b783c1041a051406081e10c3a02b24bbc29512ed26269ed814492ff006429e94d092f3031c10882c092ef0f04b51497591f225ce44a974c925b05a4496468781821a1a4b7c5d71bcd25ae0b485b700d206ca4b3c5e50bae2dea4b1c5d71bfd2586034978c92bb14b48664957852a0af24a9c39d2d6639624a8c66907c207d40f9816f04a9253e28e85211bc1252e2eb8c6c926b1e543cb8c5491bf0a5433383e30eb6257c3d887b511bd24b60af80228263057c09881b4856717d4159491d9cb20e92159c023056656a248ac0c1015a187417d491186a23eca487c06f00452436a6b936a91a70874171488799da0bd46a1481f849e3972405c013000e05123c5c18320d11d8614d82008e3b0964b788b848e17038c55b4567ac820a140ac98650acd1bce420967a8d0f031c01146178f12045c2a044eda68e4122152c79902525f3a05fc2a5017e13b434389a50c2e1b461bc92bc8d0f2694343469f87b655d2343c68711a513b605f951109d91a661ac931289db13b44d280be89db13b405f87f90da114fe17f83532a991406078900089db14fc28080bf054a541c33287f9080e0f94abc8ed32c02593c93788e31f2602e42768de28a7f0a94486853f19a20bcc655453f85f20bc46b4450197e20bcc5e840bf854a140429f86f307aa02fc6a182f519da0de41f68699182102fe15285010a7e1bccac1875b0ff61a7c288851d020e1de405f8c088de7551430b453faa1e1406280853f0e421bcc6088c891c160f2c6dc9587109a47f444683af2432289a379c6350e160f2cc4d86f330c239c4604470b9736320c04b880b11dd1b9632186fe8a7f140429f872105ee30d46a18d3d0d7b18d4c4d468f916a532a29fc53f0a0200bc34783af05f21af46768c891c0e0f2c6dc8e0b0cbe0384ac3885123fa205444697730e8a5e3c6ea834f07d11af634783c10a7e00bc0e085010c6a0a541f1875b0b120e9492680db0672257c329881f0cf2606435e88ee86730ce43c597068d1f14fc0178df10ec2378a29fc68711a6140429f82f31b06311c31a989b1af914fe2808df11ad231bc4aa91fd11da37c463786590c6a47ecc0486788a030a9438e88870a0214fc17b8bc11a8634f404b88ef240648cc685453f9be234945f895db1bd1) (ReplayFast.packedGroup 6 0xf404941bb852a06ea53bc1750f7207c253ad50f008d2476bec891c94e34ac476582be84633ac414a82710462255ca2986872f0a08aa537c7530ae529b63a981768f171e2c84c4a6b8e825da2532c41b0949298e7b081031fad287692588449433195ca8b48ad8e3205da2b9c3d9000913be4908a1c847313bc4568a18837708e42b981bb0749298631a988294bb035c715872b1cdd15ce181823b0ae5296e0718c1c94b338fcb4b856f82d615ba52bcaf329f22c8a36ac6d52e89169630c85a494a7404407c8fac94a3199cb474a4d8a3a148c66b4a4b86be0da46574a47a65a1a1a522c535147e28f40494a3f807e00ec2bb4a3d80ca01a4a8f4a39ab2e30e251bd251178928d699485b69467480c4208e712a3928c628e85211b4d0d1e9b794d7068d1bf637e828c945f0b6486f4a2b9cb209ca514d00101fa3c5a50fd2511b51287610982888a3301ec798400b8032002cbd08518943313bc8194a17807e61aa50ad4930b69284e0c48ef8942301b4031828c84cf0f5c33481c303e6099c05585a083270a541de952b24b505fe0bf8ef91e12064c78844f58c32188c27a454d9586443c2a690e0941b4d7cb574a0581c63202501c0df01c62c424fac9f51dee040c7bb49f581fa03e477346e185861b8415e4915852e24524f9c7192f4927c6abe97b493c311e42368f428bb318dcb6185d93111277625780e51cad2766ad288ee939b276488e49cb92ba40124e3c51d0a4637624d3c0f10ea9230e51888c31d8525be0788ff712bb25744e58c6a92bb03840718c3c9297199cad348f392ba4e1a46fc299291d1bfe29a85b500e64daa35bc6111df5152e1798d7a89930f1c1e48d5a85ab14845ff416f8cae12bc28a8506808f0b5435b84c905aa05bc2a5804717da48cc4fc894112963782264c2d502de011c26486b787f6011c0b789f28993379c5f686312e7a2104477896f0cee1e643088a8285ab05bc2a580471b2a2f5c28e86570c6e19e4477884105aa05bc6cb816f1b2a147402384c917ad0b564fc96bf1b2505be023816f0a3a0b5431b86b70dfe269c62946b7808e05bc28e82d5138e011c2a5816f0a3a148416a83ad0c6e369c3a088df111e1adc4208daf30a202bcb2048df82de147402382d5075a6264af58d888d6f5b9c44742d597ba258c346974d05f22f941e48bab0b262f3a0b7c54b008e05bc16a86370dfe237c35b88f314e623bc47c8841112a59ec8f895f50d1a0474b868b0f131a3172479c6370dfe0d8c4798b11131a317c1e389fb2626223c5028c7a8d6f18dc37f86b714e623bc47c8841112a47c4b9e95f50d1a04745898c610bea0be4750837713991ade35b8c8091bf18dc37f83ad18a629cc47788f910822254b3d91f113f6314408e8c4b2e1a3154b618b090bea3a841bb82f9182d0b5616a89dd07520d8c46f888d23fa59cc4f049dda0fe2e5a46fc68d144e0fa417c8b8f07922e1c2c98b8a85ab2f7435e8b8c82df277431b816f14e623e444a88ef108259ec16a854b23e20474b86924313f657ac6c343fb8c6e0fec53942d593ba05bc2a5942301b618dc53988ef11f2225490188ed24e2195c334845105aa17d40b288df0f725a3c4fa85ba8d6f5cf42eb8e0e82df508c50189dd0c6e152c22882d50bea05bc35b89f0940b2104502970c93e348cc3cb89f912821a746e2894b902e0faa0b7c66912965a3c3ad816f06ee0bcc17c8ca692975dec3cb869d1b990b564a582d52bd61dc44f84a0393ba152c31b84c91b5e17b44fc86b71b4e362405c83c706b248b2264d4f90bae13224f8c2d5028a0dfc3b9876b21a6434486a86c105e60be438f86eb2c7e1c424eeca0313ba27c2504c7b9068d27c6023854b13e2280a503c7452ee527c632b83af012e0ff447c8bdf112a14d42f689f131324d543dc8bd49407011c5ee863524a21e5c4a0869d11762f9433d85c10bae1adc60349f9ae063f04b8649f58e8a10cc28649f195f257ac71b8bd493d719e44b9ce8b11dd258e745888e8a97011c2a589630a3a148c6ec8c730dca2fda4b1c9eb008e152c4b9865913e618dc33c89f111da23bc8fe920312c648cc6ca96fd1b0a19ce333867293e72f5c4ee8bec93d725cc023854b1722604431b867b11de480c4f24973808e27ac1e586e513e619eca0c88f912e62f724f9c6e5079617845fb8bd92b0e47fcba649eda0fe2f724f5c0470a9627844f5867b11de23e490188952466199c4fd82f3189619cc61c49eb8c6e27ac53988ef240648cc2f08c4e93d7178463949e1971a2e5c4eed59724ce025a4ecc45721f9273660f989b19c9272e06f8d648a97011c2a5851d0a462fdc6cf89c78c6e269e9288941020e5ab22a5c54b0a6a011c33689a70bde215ca1149c1873a57b24d3c5350cd2070c4a582d50ee214b43b5937f0c9655a431685ab0f62135c71097f10581262621180cb09e1152e0238a930a9505be4d381650cd21ee4b479405068e0e540b7454b8cda1824af5854a8b47168c160485782ca19a442b935485ab57ac16a4963a4a2351a4aec5ab26fd252eaf5837f028a436a2a5c7a102860dfc0a286b52092435c2f2854b0f2e2d4a46fc9cd2d21201620f84a68fd30714b76479d807e01240d943f58f3a00fc1fa4755900a0314011430fa3fa0ebc1874749852a4e42393c3cb2e991ad61bf8145219d11161e091f28823)) (q (ReplayFast.packedGroup 6 0x204c4779203116a2bac3ad8e5d2e621ea41a68ac50c662b0456a80bb27661cacaad97fe958b18cc2e785210caa19d4477920311da47f49ce976501b624ec5624aeb808e02fc31985cf0a42195433a88ef240623b48fe8ae714720bb456a4a1981aa28647cb976515712ba603d96cc95cf522c9ce80e12b2e3532572c3871ccd02ce21d8439016504f60a5858d27fe036c0b74135823a04f409a8199029603ea547c633151d2b8eab58b8895bf34f43378c0895b71dac3fb4a6d852a1d6c3fd955930f20e7c1964a3584c64dfa4f2c6550b9e19dc477920313ca11ec3548d468f1b55a43c6875714d91ebe32681e10f5e15f200dc5cf003528b632a83c908fd131626291d30e7e08ac10e96a8898b0a541ee83c1038248ec15f80c103760e9417080e90989224e3548a348a1b55ac690447b87a22e02023c47b0a1a28b45b18a7516620eac023867316ba626444988bb012e2dd2516c47b14ea2b7c5168ada95c314d44d94adf8a1a11ec0238adf0ce636f41af86690bca257c3d4892b1b252b7e286847b18d2143423d85e5145a18d4c418dbc95b70bdc56d4add94e634ca56dcd331a26195c54dc3c7154d0d6e03d835b033526e65ca938318a11a6e4dc867a88f7148453a869b008e2a6c133847b0cae2d9417b8b328d37148434d4ad986ae57f234dc69b0cd2011c339895f0f522b6417b85e506de19ec47c88951c6e29d44958cfe95b312e4334895f0f5219cc1338a751a1e17941af892b1a012b460978ad109752a6eaf5869a951323bc55a469b8d362a242868b0b14ea0bdc5824a89808e196434d82670ce629d4290847b8c6619e454488f9112a22cc23d8b2a95231484459469b94ea011c34d850d0a4219cc54884b9817612e2548cc2b18520f1c548469b94ea18cc32c85210cf223e444a850d008e19cc34d8a9a95ab49446134ad1853a0b8a554c3cb15512b3eab58bb495432e5c3378c30952b199c158895e945b19cc0234a23a5aa30aa39bd1ef05111cb61c290db145a0d949a446f184f21dea35cc14f079e1cb205ec6f10179143602382678cce2332023c63504ce29d42868cf51682011c1fc8d731ab21794aed9883179a0ffc620450d8c6a29d4133850d05da2cc2286c04704ce2a5455083ff0bca011c1338a95154219a41eb8a750d72038c28e8a7311da23bc47892712406204c176865714462eec3fd8eaf14de0fe4c408e5b0fe61d1435f8d130f221ea4286850b06be5ffc37684b10e6d2a8653a82ed185d2a561338047152a14745504acb9a964e0c5e646b98cd20f5c5ba85e50d712ac6a878d3295432dd42f287fb31062a8254ac65907a2104433c80e511da2dd48fe87fb25b22a82133c52104cd1ae63fd8ab10fe512e63198a9484cf011c53a826709721fec96e86b90bca22bc33d46b98c6633dc67886570d721794c4188ef184a21041ff96bf176128667cb868181766102133c04704ce0ffc53a86810cae1ae447692710cce3abc503c0e3140d1a06319840505da30c2133cacb0cd229d4023868101b65bd450c826715871fec88942678d0219b4561865104cd286656786570d723abc476874514312b3e2f282ed16652b2e53a80d5008e03c43fd8f97200a038c55c4ac38cda17b42968ac2943349c450c4ac58c6655ac68a988316652b0e3fd910a958349446294abfaad6565c6834abd85a60b448044a35aad632322daca350b6925b61b4896c957702e405d8bb0957302e405d8bbc956b195c35c4ab38bca17842eb8b6e9563609c88942a586de0a921c5c3cf07150b16162936480b70f9402d46b98c661ae2417c627105d29be3fd8a6e9433145450c4a478782291a137c3b304dd292e1b88a4a955f170c8fb45478b92151a556ca75017d2a96031942a94ab0f2c720482f8c3a2952398c35f1e5d00c60189102898f0f849c24033806620ba023c731008e131c5528d7316ea31ec1e48aa98cb22a9a552c731008e131c32b8aa507962a9c1e5865716820c3c96b4aa5961e310454fc63507922a7a3c0c5e506de0f2c31a83af0035011e39880470f02131c5528a7e954f0ebc31a847e954b195c552838707920f1c6ac83fd14ee35d2552c6350cae2a7e1d7847f8bca11fa3c0c51d16e91cc629080468e5b0494c3f44c7929e011a05ed20b0f0202ce7388e5b017a02cc39687310b31011e02384c7153e2a941e58a90954b41fc59c4aa1a5ba3712263c4c7153e2c1c2f2867b11de480c51c4a9f85e6011e2638a9f1ac630f432c88b3008e33ca54fc635098e29d4202980a9537196431a867911da47f454d88ef24062a2496c956b1a1d2a6e5b192d91b792a6632b865918d52a56459956b0e6a184ca674a8996c622cc59644c79512131c54c8635168235cc32b867911de23e490188951c6e356453b95ca9513011c2638a9909722a2417b8cf6951318cc32b86b911da23e49388895151222cc54a44b9964e12e45a14a9985e6131a54bd56b17612a5671b8cf095230ebc2f2836f30f5131e5488de1098e19ec47792032ad6011c6904a918c6a195c548867911de480c5404a918c6a011c547c6570d7222cc4778e8b1a012a36acb8bd6951319a4b4796cb0e8a2a22545c2ed1a452a2606d8a18950f565c6804a81ab2e364a53fc2f31ae529f61768d208973195c459429f89720a7a53dc1031e1129e610a86e9007e0a22146c287051a) (q (ReplayFast.packedGroup 6 0x65223fc47b134a11fa26fc39705365852262c52b2ecd130ebef93cc871f0e3c223447f88fe5fec59e447f85e60bb459640158ff203649c383e50386198c32486cd122614acb27937f2846076c2d5812f002911ee23d950f08fd064e993971b2fbe064a23fcb5716f22cdc3cb92b9127e22e4a658b7e88f72dac5bc8b5708f618fc4bd879724a20bdc58b869d12822cdc5af8817017a0fac581447b96d60bcc5a34327864e5c7a206c003246e443c3e191188803465c8e2846f1ea90e3e8a783388677618c44e8f4086731c0c9b782e4864f02ec05c8af482df07041e087488247196c05f411f867641f2058c339270501e63069210809f013c03c8047017e05bc32a847f0d522a6c6c3407980f202c4335840c8163011c05f816f009e173c354847a80f3013c0b780470cda03ac31a80b311e2204c41c88ef2406210447688790b9e19541c78ecf1b0e29a40a9835f0f5a100472d8e7130aa066c19397ff023e048c058807909be5bca24ac7ad125511ee6c38a6118a10b9e31a97c882df11ec173816f009e011c05f847f092a11fc05e86a905ee341224ac6550d522a9c1e48d4a88ff1aa46c9447b85ce19ac0b7840d8ac6011c3368603009e179431a87a1221e238c05988ef24061e5450f42178d46085a173c04f008e0b9c23d8635016623b48fe840d0d52619c6c9447b9bc6238463e42e7809e2b1431a82e68877147424a42e7816623bc90188ed23fa10349ce80db05ce2b9a206c6a918a10ae609281271b51085e3ab82b882df013c0238217017e10345f58635016623b48fe9867172a23c440988390b9e19541b78aa7079205bc5e64439887210ec2cc440d8c6a011c0278217017e02cc47788412706364c1d7840d11e2204c41c85cf0caa0dbc23f83c902de2b2a206c635008e013c10b80bf016623bc420938311da47f46c998671371085e23d8635008e013c20680b311de21041c793831082085ca308d04842f1fec9c3866b1d5e1d4c1279749108239c405788191c7a0dcc19b93d90daa085c65a93ff2dc2146223dc635008e013c20680b311de210447691fd137211ec9ce8acb01b60b9e3fd875b05cd103660197291b550fd61e787ad1d510e3e3548bda86730494b74432f828a0dfc84242fb82a6054462d42e78b1224ec206413daae2026c1cb833505c502f61ee83c103860a5426240b38caa486a027c633008e013c05f86550b9e22bc33b404f817a013c19c8633008e601409e80bf0caa19dc47c889501661aa471b8cfe816718cc32a867711de480c059836f11e2204c335866d075e1aa41fe97c9154e1cac1c78cef0eb6257c3d487d70e1a1ddc29686330caa19dc47792032f921cac3bb8f910f1e23c441c8d071a120be4257813511262094527822f2c4e5704297828901ce47bc260413d8c6604f432a867711da23bc8fe920330ce2b5209ecc350f361e0205ec0470672013c56280bd01660f04450804f078204f212dc2f9195104f631985cf0672195433b88ef24063e443c78aa7071e1aa41b788f1107222d44769271009e0cbc6a68521095e2094297813d242e1eba05ecac5067218cc02780470b9e195433b88ed23fa619c47792030782070405982fb147102ce32a8a9e809f013c19c83af0c66011c05980bf0caa173c33b88ef11e223e4901883910262254b4a850d017a0dbc54b8acf02df19ac4af87a9089e1f4cbff942326fe1c3436180e702960cfc19b8263033642dc1fa825a817b0ce402380bf0b9e18cc32a86770de623ba059c04f067218cc02380b30caa173c33b88ed11de47f4420920330ce59ec57140b395be1e6c28a88b30f0230d2027c04f07c61d6c14a82e305ce18cc0238339017e19542e7867711e220e41f380b32ad24dfc0a5833f13a60dfc0a2932110d63e12059c6330caa173c33b875b07c60a5417380db11da47f4c3380b30d522e32059c6330caa173c33b88ef24065f247c888ed23fa619c42094a123e261449c1811f09862b044e892830f2202ca027c633008e0ce405f86550b9e19dc477920313ca143451b85cf0caa06f4319867711de480cbe4884130a2130ca1f853323e2047c9c194a111e220e447688d124e2353451d813d01660dbc0cd859b0a0a05bc02780bc8a1b18cc28649e58c6619542e7867711da47f4c3388ef10821434b3d8b8a8a1b0ebc516433993ca0ce42f285210cf623bc901850d0a422a3a19cc33907fe0ce44f28ac513ee1d14ba486330b9e148432a867511de480c42088ed24e25afc55f8f75146d27de19c866b1d5d27d633583e52c9127964f289f5067121b60a9886c93eb27d45568521078219ac1f286a9097e0aa46cb49f58c662ab42e785210caa19d4477920310825afc54649e5877a18cc55685cf0a42195433a88f1107223b493883390cd6011c1ff87fb1d5e55643a289f501b65dcc4f249f5869a4e1c9ff814b066e57544e9819b01a201dc4fa49e587fe18cc55685cf0a42195433a88ef24062104b5f959717b90ce619c8a190c662b142e785210caa19d4477920311da47f451197650a190ce650c8ac5008e18cc2e785210caa19d4477884111da47f44fb96bf172207041e089e505f70a541f1875b0e924934b8d833905f618644af49f797024e741e280db12ba0a544fb4ac5808e02fa50cd50f008e02fc31985cf0a42195433a88ed23fa1fec50c83bf11e2) (ReplayFast.packedGroup 6 0x23bc139c5cd1dfa3532112ca0300e20ffc6a341d3877a5d820a6c0710cda08941ff87fb270e2ce46a68bc5009e195c28e8637077617646a785e50cea576c0a6988111de33bc6a8844f0f1e21043a081d31a92181c50f422580e2280c6a3414d80e229d44fb8cee81d71abcb9a40b38cd60f9432587cd10cd01c6038950f00e202cc0758aad14062f5c6ca82a30a3a038c31b987111de480c42088ed24e2173452f865515ae5afcc4096bd1cb6365c6c9878f0d921e4408e956d1b224a7c3a386a081d719ac1f28a751406070c8fd928511aa0f0405f805724124dfcb5996f712a624740ec83a5270e55a40d08fa929821a9c21895590ed61d8c2e68a0f1b2501c60598a0315821fecaca80b3158a280c560964d0cd61fec03882eb176502d605c80b71a0901c603890c707ae593c5348f97044a02dc67f40b381d6280c2f18aad14ea19ac0598b4b15f218dc32a8eaf0ff61d145a880e314e623b49388f7514764a7c5a784ad169a1d045358285148502ce50180eb0bc62ab413980b3077a29d43358eaf0ff655643a293870f52113c05a40b38c6a02ca05ac34d009e1d042e7866d11da23bc47888130fae1f4c38686c30efa149c30391bd0b9e0bc432a86350f2209f445e8a39086a12c4259814d17b228cc53380b5087109f65ee8cb71b3e38f413e988a84e703ac50185e3155a173c027865517ae47849bf88ef11e2052c901883915d232c446f874107ca19acb59937f284629d45018d9513ea593caf697a10a3a09cc16095d5072a0e9c10985d9049e365c905878f0f19178e56591fb009d03ae55f8ac5009e19ac5018ad5038619b475787530ff61d149c387a90bc603ac55e86550b9e1b6c373873d0c6a29cc28e88ed146e052c9ff85512dea2a5c303933f14c5178e7578745153e18dc2f18d070bca5b3c32b8d09117a12b4b7c45e3abb6579c42096cf11de2a6c2f189f91b3d2b566808bd7159f576c6ca4acb87fe2d2a562ca0307fe2b061768d00957f0bb45944abd957a2ca457c95db16a12af633680eb0caa173c31a80b311da2a7caee8d0719fe054c51c4a9f85da2eca3c5c79517bd1b9e5ee86e71a0d06263c5818f0312411254dc2ed1a112a5eb7a93cc951f0a1c01397e6951b148c28e8d9e94d30bb46464a619e063cfc0c28efe94af113ca139568949f192c210857c8f9b189c3e648eb9ce2396c05788ea8f9b192c3e6857c9487096431a867705e223bc9018a56917b28ec45e8efc94771474071850a8aa3149c2a84a398a3a28de07196de945b4a7c5dc44bf8a4212fa0e9c64b050a1064b20862703a615f2511c5232bb127961ac89e48a8b108c210854485d70bac5d14a1f886a46f250cc29727e9280e1798635075e19ac17b8cef155a61c447c88953132351490482f30c6a0bdc6778aad30e223c441c88ef10820ebc32a83fd1a9e173459c804f06de280cb15886f023a5a6c6a44a0396722f14c28937f020651a24fbd5db1a9927963d690ae93c32a4c05f49ddb0e202fa4e8c5cd017d0b5628e82d4937300e499f45bd8b7a301a4cfc66d16e2181c889493b823a58aa350c71f0d41006e32a83c7075e18d41ab801a8bc7178c93f42cb837e053c2aa81e5059e0b2cabf48af83860f9406c9387284622bc9bf492b8ff61d6c75147dd8f2e1f4c493892911a2480c3ee43b18f6e1ecc10588a2854f0bfc1d8888f054e21ccbc848338c9620ca489c5ef1d410a9e446888f110a480c1534823872e54cc41182e291c71b5c99e86dd0ee90af631d82bc914713c48e68421114520d6233883491c30e54a0b48b387860e92457c2db2e21224e25782bc88cf119c4f0840088cf119c23984751e8d062e828904303163be2435cf55229a11847a54835b0de3d4a40dc04908591f8ebe8918885330e7414c80048f03000c82887c320a51bce0c086f286830e741d0837706811de619c92a482670c0409995308333176c6ef4079824a066403c80b08e471744a78407980f220d21c4c38910351c0e0a7835f14851bce2ea871c8d9b267caa886cc89e713c42798423096e008a36ac65d0cbe382a262c36309890fdeb5a83f72c111b361d9975c8b1f0ecca7487992e55158e1a797908a3354f41c48a548a2b0d641c545098a62171c2d444c586da32f223fc7ff25a2475c0e685ab0d2911ee5018b4301c22c1a0e9c11d03a5100e2988402857b14c42c74015934a005209ec3d30ff61d6c09e8e5c847f08fca8782bc88271ffc4e4439f8cbe1452193d30d2cc10af611f847b134a0af459882ed16810af6ac187ff064d08fe23d89a5047d09d63228578847f08fc5a082f316c508fe23d847f0a3208fc5858b650a2e2cf407184af0c7e1fe400a80d915f61d1405c96bf077620fc422884905e249c441588b912862c7c284810b099a131422c8b60847f2cf406f83d1037e078c31f87f90cc62d9407884af0a2e197cac3919b13ba21343a28841104a0e7c3fa96bf0a5e0e4c1ce83df15f61924316823f0a562d848e48412847f1d1459e823f0ef21dec55e872304ea0af211fcb59167a2c7c11f85628b370eec8d144c58cc61fe4262809f0e562d9c3ca87e28b330f7c0ca87f504861ecc3db8753115a1df228cc51908f5158e11290088a671d144ef45198a320bcc583863f002a2bdcb3d88491286494459c451985e618fc4bd8b388a2b1d148cd450d849e)))) (q (q (ReplayFast.packedGroup 6 0x39c09d81b9092a57a4254841f0e360974011813306f91256b37866b12be1dcc402825d0046599c099830507421f9a21cd64d04d2580401f933d0af50a2e33681d70a5a02fc02185cd21fd010e04081d70bf6263c040804300e217bc126c439017d010e04085ef017e195433583e52cea17eca1188bd0b82075c0e1879b01ce03a43d484952b6a1934904937f04d247d402196010296011425d933d04ca130437d87090a5e0a2c126859719aa18d47e34557b132299a24ac1d701aa19b404085fb0a5a22f4c1a41d783ae4dfc0ad866b07ca5acc04081c3092a155c29b87fb1db112560eb937f0102192c1f2866b0386068c24a94212c9e18b42b285370ab2500476c87712ce11256ba481d7810219ac1f2857d03ae1254a11457dab6a233cb2741d7817e02041e181d70afa16fc35480708e8f26849c345bf8a22192c1f2866b11ce1e6a2bec5fb0acf1aa454641d7a6fe02041e1856703ae15f41f281c302c6056c15094228afb0f9433593872ad21dac3a987630b7e4dfa0ebc56707860f9433580810b82508cb3a867b2f425bd447c933f112a207432583e503864e1cab4876b0eae1d8c3b382db114613cc8a083a5060628447e581d70e8d159e1e183e50cd602042b3879b089e15f49ff80e701d204ec2e186d70f060cc499e97f1211258042a784e51066623c99f81b927ae22722b3c0bf0caa02042e0942301ce03a43cd813b0cf6159c47648e78afa4ffc07380e90276170c198908931722aaa2dfc64b0386058c0b0815b0aae13ccb3e85be906759c493d481d903a4dfa150d70f2fb20a8240ec3e503865f6cb4645c38c9615e42bd8539084603ea2bec1c302c60584bed9601074a4cf414d813b11ce09722b3c8d126fe1ea4325814b02c609742cb9601084614bc99e857c8aaf192c31684b71065125624a85ef0a6a19a40b285b70c96215c03780ef0832149cb1444958bde14d433481650b6e0f84970885700de039c24a44398c6a10e2272c5fb0acd125609d970a887319544c843ab9a3e5eec6b1408188720eac54980bf09ca0204b268a6113a2125221cc0810756139421c4495892a37342ab8d1681030eac2728a93132e02fc1ff8071103a02041798a7c8103170c32a8080903b170c32a89bd1ae6207467b49bd8b86195403880818a3a02024cbd37f02962a4c05f879b0f52394493188f1155d13969bf815b07ca19acb598a930386193c46794210c0210ec31690a72b12068c0cf93872ad21dac3b384a909c910e66848daf111636a21d5c3ab132e26f421c8ed71516359a4dec99707560bdc1798cf8932f0eac4de89971a46287c6844997875626f44cb80bf1dae2a445f74997875626f432a89972e922fba50fced713b31aa405f49bd875610e40b289bd0c6e0bdc6848d3b14e623e444a868d05f2345c50f8c96937b0eac17b8bbe88730eac05f843914761aa468444398d522f7a1d5c3ab13b210e453586b7ae7a210447785d70d6d10e64ec8631137a5cf442088ef14e60bdc21c86b78d6e16a24dec3ad05ee26f468349d987563b5c4ec8bd70c622fb45108a72943f1ee453149d993b20bdc5de86570a3a287c04049d985ee2eca1d5c3ab017e276455743ab87562a7c03843ab87562a6c54fc0bf14422aba521c79914852a6eba48bd6875702fc32a83ab075a0ff21d5c0bf155e23bc901950b017e19545d983ab07f92a46aed8de694d73b5c534cacf1a01299e17b8cfe94c70ddcad94a619b8e173424a4a4dabd602fa521c3532f4512561a984948d9b0bfc1a986cc8bc70e8c39441ef83e6178c0f74a3b8caa265a51cca99152231a251bc3bb0cb228ce1fe8d228bc3199c4af894b0eb652443bb87170bc109f632c827c8d932e241dd86c907f9287e2eb8bbe942718d4c368f2d1282236c5cb4a0fabb631aa501ca73186127de13380be8d031a0458e8c2e93eb2a8463d44118a3a038420849b3808a54e24b4c51d0a42337a46fc03904d122f60d3937e913b02fc45e88050cda293444e85cb06764534211852c917b1734c1b489d99920bdc64947e7ad061eea3cdc66b12bd1e36290851d05aa577469947479922323c4fd8b9e8dcf5804a0746af8cae1abc3398c5e8d93195c61846c387960f3c5ac46af8caa1e6a2f0c3e30fca1ec42f046a1a6065fa233ad73311dd0ceec31833b113a25a43f3467188be46da0f7c1ef03e64cfcaab45e3aaae01142d245e1874658922ecc3e12dfe07ba0c4c18914c106160c28a128b9f019c04845b58a4e0a322a2c66b2da512fe29a81c30c9626cc25a854489670b7cb40961689634dbc146443b80e6295a1fad46702ae47f4476950530e2183433883f4801f003c0db44398bae34ea218d2750b690bae5f6866f1a410a161dd83fc84fb379c4008d2084e7166c2f092f6844b01c461c827d050a33bc55682251a8e0bac5e2863704e623b48fe94671a8a0dd440c42eb84fa49748fd8d4f097e352a112c28519de2ab42e6807118720f2c112428580e230e432c827d05ee351c1dc8a9107fa352c6a7925d178a5774aec85c10bc214442408d48829b173c0a6427d967201c461c865904fa35440a8843b1a9909f659c8071187209f42f2863531060fe46a2427d967201c461c8aa91a8d0896a0c8d4c829b5d949408efc80e301c45018d472a1e280c038814d1a8e3b5c6a88cef044a2f1431b95e71082) (q (ReplayFast.packedGroup 6 0x3402f827304fa196412682858a42575cb5f427d984e2e241f58841151230c2139c219006a01d492e800d00be3414928894111762b7202fc6370c662eea006c273017e017c006824d0c6e01d410c898d13f234ac45b8d1084e7017c32c824d0c6e01d4325827304f9073e2fd8419039e241c08e80af05aa55b436e883284fb003410c827c84e7226c20c85fb0a2219e4477884124060b6a02fc00d049a01d40218219185a149c44d400d849a18dc03a864b0086086400680bf0a6a17bc02f865904e50036126800d11de480c42088ed23fa172c31b8075006a010c10c82eb28ce0eec73896bd0fc21f7c057811d0e561e3cb8a84210ff64944142828b19fd0c1e30a883c85d71aa4613427d8d52340a126c219006a01d492e8bb32b2e250445d80971779086613e82190c6e093432c95e72bb25d1c51842d58bf655b4b8585370f3d08661268659006a01d492e863504fa0b544f5821884fb0ee431a807504fa17ec01a925d09ca149c2b0873d0e72250445d87fb0ae6277216dc8eb0b3509f613e82db2bb6579c42489432466367a16dc24d04fa1964511428b8eba207a13ec03500ea497413e8bd92b2e250445d809717ed09f631a824d0cb200d403a925d05160de413e88ed11de47f49018523080a4944112892b17ba08bcb7e8bd4851718d4126865904fa23bc9019251006a01d492e82f5174509f62918678849b00d403a925d008609343cb8a12849b00d403a925d008602820fdc5ef037101d603a824d006a1e840fd8d08849b01d4126827d2b0600d213ec65904fa288477d4285b01a089213ec659050a2eca126c0352b06010c3648075806a560c03a824d2bb65cdc6d7424d8c6a2f7c0108c0680eb00d403a824d0bea175c561424d817e195440040a188722e3203ac0352b06175c02180a10772159c03a40a18c62148c34d80a10cb22002050c043171a02845cb407580ea313a102c205055e3e6a102c9db228d07ee3cb87fb2259003e00781b882bb196433a867680eb2e4cbbd8c74806b010c01a807502ba347c6158d010c66196429089ea82bb00d403a815d03f6196403a80351b2618d4acb8941129e60aa0fdc075006a010c51c41d78f325ef20aec94f097101d610280750cb218cc0ae81d703f50576319807505ee0572102c07507960bdc01a8d052e9a22348fe95871a6507ee290867882bb626c683407585ee00d40218c2f184e565c4a088bb0499017e61380a1186100d61028043006a017c6158d010cb20ed403a80bf10d228ca03ac05f006a1aa4680405f806a0814021807502ba21a402f415d840a01d401a80bf02ba121494b80971bb1057605f8aaf0c6a29cc6f34075806a0814477920300ea21a40ae4075817e23b48fe8075006a23bc90182050caa5984468927103f612144e886a914be36549a78d9101c218d43f087df086a4a7c18587330e5e1e4430a8faf0f56189448b874a83f700d4477920302bb18d44d8986c80eb00d402186a91899017e02f863514e609f202fc09718d500d610282f702ba017c01a848520fe01d201ac3cb11da23e48fe88950069017e102815d05ee010c0fd848500bd07ee4b98c2680eb01d4681405f986230b428e805e82bb0bdc021828b02ba07ec145c8ed11f247f444a828b079600d6b398034851723bc9018c272a1630ca0aec65902ba22348fe96731df634ea0aec6590e4e05720fdcc330c62280a01ad74d1a0d005e01a81fb002e03d212ec7e90c0108861c9976a840b0bac183804315320c3c19180db04ba0a2c16d884d11de088442688ef03d6081455a83cf1b7a1aa43398de287eb36641fa8d8485d70c1c0218a99061e18dc53482eb24661aa44a080bf117619e44fc89c685d70c1c18782eb13623cb451b42eb860e010c175830f860e010c5c8865917ae2fb428e863513d50c1e18386e505ee010c18384951861057677d8d088267057409943078646036c183865907960c3c0f5432380860fec191894f1532159431b867911de2104ae38a6907d6347a2b2c0d5176e2e445f68beb017659fa191c3fb00860c8c37286370d02614442088ef14e627d21fdc0430aca2a6435e8a6907f63484aec8511138e1adc44d8de68d7b2f5c5c88bed0a3a03847fb852701422fa22b2c3230dca15922dfc3cb2e9d159e32c83fc8acb0c8c021849505ee30c224ac04307f610e661395db18a50c8e18386bd13d90c1e02182f717110bae5078c2a85b7480c543884124063b5454042a185fe0d4ca9f428b85d6378212ecc2b18d23b5442088ef156a31aa126cab5186108665d98bdb04322f72110d2d7156a358a102cd93156a36520ebc3cb12e902a63d48223064502060a381c52681010e0eb80810086497476b80bf0caa10e402180a91dae093403840a9ae92010e1f2866b01020974102825d00860f94335808103860884a118165131a14d42db800b03e201bcbec80ef015222ca110d64d03ae02fc11083c304ba508cbd085670a22010c1f2866b0386248415093872ad21d5c3b393c927d212a48f797e1011e26b44b442218786097402194232f425bd4b2683e50cd6070c49082a1270e55a43b5876705b60e9418386a7044245d4bf0828906f90976549828b0cd6257ca1180e90102039c09d8043017e09742b344398b9a1e32145ca930cd6257ca1180e90102039c09d80430516097621c80e914ae) (ReplayFast.packedGroup 6 0x15f41d5415da6fe508c029805b0346028c94a407180e21fe402985f902ab1e8479a4071801a01c40aa82f31891055600680712c7a053600683b506c60bcc1f48d7f111a47f4b3941358c7625ea038d58300e201643d089b101e203de4ae90008167198c3fc93bd07be1fd40ca89ff2b120552038d58300e1025e00680e101be35fa038c00d1ad65b5c0068071250a37ba038c00d23f637940068c710c7619740df83b5112637aa027c5c70645011e00692512a1618fc7024029801a37aa010d78f00365c6c00489570dc2087a00dc29507b6474c926823b037608ac15f400d801a025c00d8071004202fc3398aad01ee00a432b82f71a0d00a60238aa7078e299a010c581004203dc1d78635012e61c447c88950aae18d4c3880f705f2025c00d8071005223bc90182e70e561d747c8878f11e2204c2e68581004219ac4af87a90eb609ac027836f0fae0bdc3868c8d2b8208bc0738a791469013e04b800d01ee011e17b8b28804300a40068097003601c43ad866b12be0f94010866d052a4934b41937f067e23fc95680b30c06096435a40298c6a003407b8097003601c40278047169e02fc17b865516520a1445083c115f1003607b8097003601c43ad800d14ea0a54b0688a10c6a54cc1ca83a7026a1d040068aad0caa01c431a987107fa23bc47c9203112a3e44c4c878f0052362c17c978f197104d60068aad0caa01c4482987111f22254c4c81351b0e0a145ea4135801a2ab432a8071120a5e3c17c8cb5050a2e8a07bc0970042006c038866b029a2d2c2f28635009e365432b867711e220e4477920312be03dc05f8aad0ce61ed43d8934f14d2051410583fd0fbe2f5c3ae8d970f1e0ac429a8135149d03de0108097003601c4335814d1696179431a804f1b2a195c33b88ef2406257c3d4875b0b0205749a78a6907fa1f845eb8d970e5616a43ae834d01ee0dc41358cb10e3208bc3bb96270b690576010809700e22d2c0278d950cae1d6c335895f07ca19b4017924d17ae4dfc461920b067e23fc6cb878f0165053604b8021003601c431a875b001a24145568a75052a58344508bd70caa1734a998d95072a0e9c14283fd0a3a364c6cb98810e821e3c014401b812e053415b801b155a0bdc613401b812e0adc0ae8b09029a07c400d8c4b05f2305c17b859305d50ade0a681f102ba025c010865907960adc05f8aad0ce64d3c0a2980f01c22a9c5a842b78796025c31a989b17022d420a6c1f102ba025c0108c4d169618d40a68d990ce639dc6c2414d812e00840a6415d812e0034556865503e20f8c3ad82952c1a54cc06d815d056e18d42338b8d075e0a14c3883fd18a223bc47c8c550c9638f444a971b2fbe4994c4c85530b26312a15bc15d03e2003455686550782159c91d872b0c6a173433b848f11dd05760f8800d0eb6583406d82952a662ab432a8a75012e008431a8c4d07ea1734c388593092223bc1c3920307fa1f843ef8d970e561e3c099822517ae0a1471e924502ba364c15b89ba844b0f04343923a83e3025c11282f3012e008431a8c4d07a210446ca414d829a3652023c04714ea003204bc09708fa18d41e2804f0bca1aa43d295970f52250445d867b0cee194c32b85c30f3602fc0f884050792132453b8d7a83e307040108de72df207c42b089c68b8718d404b85e52b2e250445d86770cae1e5c31e802118d6101434e83c90d5e310a2d4c6550bca013c32781c1030219b447688f111a220e440981350fa61e3c3e6862d0a5e14e42cb814b0b8603ec3038527135d0f1604b863500421794b9487a52b2e1ea44a088bb0cee194c32b8bed080a0f141e487f70eb62f3a04bc09714ea27622b3c29507c61d6cb8d402981ce599c09d8255019600a22b1c7470585025e31a800d0d521e5c05f80970d3a5ff433982f71655025eacb894111760034010809716c9158625b85248327192c55540a1852a064a010d50f00420efc3fd957100421feca1880a1044a18d42b082ed184d15861e882ed0822341a050c56100421feca1883d913b24b7433387f30f521e940508b0716862cec31a88b68143565c49b894123fa22ec4aa8097162100863fd80a10ac659bc03893870f52159c3d2863500422bfa2b3d66f00e24e1c3d486a9155a159c3d280708acf18dc03887972b2e3cb44a088db1665158e4e4800c814302843fd875b2a1e00344a583d9277204f404d899f22520e5c110838108a20b8c7cb871b04e244749b890b48143158c11287fb01e2543c80280df014115961c0809a8ac71fec0788561200a543c23d85632e521e5c5098b888ac7196406f80e11d9e2f3a2b0d50f00190e4607083912df9015e0e183c12d66235402b891c89fb210c41c84fc8aab2814622417980ca05e22a8c37529ed0a5e15f82c10dd20a5c02284e101a1148e097862c8a430024215411b925a046c01144f38a6216a225cc87f1102205446c96dc8967113c9c344958eae1dea247d20305cd119e31a85cd2b9910e60b281b2880b258cba644038c9613ca1fdc65b0e450c8e31d8402861f18ecaa742db8cbe466a16ac3a90ac50a2e259959284fb1cf42a842738b82119a126cab32e2508c632c86d4842f1ab410b4219844a354a062c0c51431013e0c0804e838b39f43e04075879a155202fc3c10461010e0e2897e806b123c4f7400d843201d401a804324ba))) (q (ReplayFast.packedGroup 6 0x15405f813726a656d49ef8869136504de0068055017e00c40fd834d008e1e84be883ab070e04dc0af8169023a097417b8d0d1a360c3c6a04169af9a06cc85380c31259057e29683a2826f011c02a80bf00620e1c00697d10f42199c12c895f0b4e3c5c88c846521f100c602a80bf006204dc326853503ba4f7c20e859c826f0034be887a1225a00c60fd804700aa02fc0e0866701ee00c49a995b527be121420f855f014e034a07bc5f5034a06ac047837d0ce61ee452c899911c247ca018c00d2fa21e8402a80bf03f608ac1be8247006205a40af81a101ee180485340f7801a011c0fd834d00aa02fc54997d10bea08ac3d0837d048e00c40a5866701ee47bc09b895f0b6612a40ff83af02de29544ce929c83ff0034b848d26826f011c0ff823a81ef00340fd8055017e5f442fa822b0f420df412380310cce129c2d9895f01ed00c602a80bf0bea011c0c081b3026e00c212ec00d1b3637bc1878dc081ef015405f8a9301e207fc07b403188a2424478b910f223200c48f790b10d8e2b1c3e18821000624243f287110dd64492018d11908a212ac87487710ed6149c88f912514524cc40188f928457015405f8047075507ee02a80bf04ba0b9c0fd81318c9a04e429a95b50bde28fc4ca8131036a05a430041fb801a0b9c12e81fb008e015405f87a12fa20afc8f4975b04d608ac0b5808905d60ff43e791e487fb06b42d391c308ba115c8ea91ad06464ff2175c00d057e09acbad8a6304b10b9e12e808f03f60b9a12ec1fb00aa02fc12e85ef05bb0034be897be84bb00340fd8055017e06dc0dc816b02725d6c15f41fb80aa02fc33381fb0566097432685350bde0baa12ec00d00aa02fc33381fb0566011c3d097d104ba0b74bad8387230a46048c1846129ae45c216ec16b0f720b721fbc16b1411097602a80bf0cce07ec1598047035a0fdc01f842b07ea193c85384d9010609721fbc00d034e5f443d0866707ee0fd4044808307fa5d6c1c3918522ca115c8b888a90b4e257c93a43fda80a294450483030ec61d4c3748e4887ef0034be887a10cce62ac504975b070e46148b2845704b245c42d3895e8567015405f81c10bea022c047813105660fd49a995b527be029c2af43f5801a09ac1e2c7a12fa2435a0fdc055017e0f1409c81fa878b003402a80bf008e1e84be883ab2eb6435a1d5c67304b1066600681991bdd0a7633383e312be0b8c14e82b087470e8c1d58f6308e63d5a1d5c47908ea47421d1cf5f23b611dc8e54387801a377c17b8d3086471384a564301801a584a139c83504e60c04200846b23390c0623b985285fb00346cd87991bdd0afe00682be85d728fc434899485cf011c02a80bf1296322a15fc7a10fc50ade33381c10f421b5c09c93df0abe1fdc1c9882e8543112c2dd4285801a596a135c00d098a366c1b38cd284b30034b0e423b801a58ba116c00d1bbe0bcc6b8422b801a377c1b18da4844b441c0848f16808f543c023805380aa02fc2f9805281ef1e844d880f6808f011c48283c100aa02fc0e087490cce19cc3ad895f2c725832023d1fb008e07fe0068055017e2a4cb1e81fe808f00341e081dd0f425f4446a91fb00aa02fc6b58d9b1bca18fc023893724e237ac07184af0a2e2a4c33380f118e2245472f90310cbe24b429688890a0e17d48da421f801a35ac6cd8c711bde37ac1e8950b1096561a0ffc00d03fe5d6c17981f083ff00344c682f3043236041b1981c83e3003410c8d791abe055e31f84d0825717f4095405981c20a8202ac055134a0162059c63f12f5016602c80b300aa07c4ac1800d1b1e31640ab865d0f5a366cbad85188167003402c87250166366a0f8c00d120a233c6868dad111636ca02cd58300b105be0068c3718fe222c642405980b201540ff8797001a01640f8975b00aa05bc10f937f0f36052c3d482f7001a0ed468d8d39045a18fca96887a843f0bdc0068d1b186e1eb4beb416f801a07c4bad805900aa24141e083b502de0bf42b389572476081c3958313249e4bca0ffc8cf005e0bdc0068c3706c6611444691fd2ce634fa0f8c0590167015405981bb85ee00340ad82f9193501c631f884d10a2480c40a97b52eb25dca02cc00d00aa06ecbad8dc105fe01c469381f11bca233c02c41f1801a1e5c95c893f1172532c6f540718782241403841bb801a01540598d272c5a056e3ad83e3045e0ddc2448f2305c61edc14d854f074502ce02a875b03820f0414a890502de164c00d8567060254cc11280092a52255a038c00d1b8231c4906888103ba2364b5a8dee80b300346e08c712b4237aa02bc00d1b8239146384055ab0601c402b80591a8e015417b8cee80ab4a146a787a10f2a015202cd58300ae0574059805700e20bcc6268d8501be0fdc02c8d9681670bcc02b8071158219242c083c103fe211c94291f3002602ca02bc071043200340ad80712c9a015c1768d0c82b70034038815b034649746db41a3801a0bcc6cd415b80e2056c0d182f30e4a0034b6b41a380e20034179950f1b35056e0068d8f13523162038c07102ba00340d181bb1ad607c4038961b00af4dfc0ad816107ca19ac1e088d500ae254c343856283e3593403841bb87fe01c20d1c2f3001a01c4b26937f07fe19ac1f28dc102965d6c1e682ff0f5a0c9443d8879124e0034901956724a237bc307863f250a) (q (ReplayFast.packedGroup 6 0x2c64cc959e80f301e430580b089fb1ff496e43fb8f2e0e261d7984514aa20c444741eda26a168a0eec12509fa5af20ebd54b0712249a072cbb30ac603945c4866503da1ff40eb809f177e475c3d483b503ba0fec76b954b15e90fee5e081dd0ac607b48eb87a9177e18ecab394dd24a107760728b890ac60da41a98af52a0e2ed20ebc56303da1ff40728b8907ca077457a95df1da6075a0eec1810ac607b48eb80e51712473c9e28bb92526036c3d492d10e8a052c3fe89a5091a07745de8a9710422f042d594e10d2a10ac3b4833a81cb03940f6cbb707f6158a072c1e301ca165c0f68af48b2f158c07281d70a2719143ff88fc81cb158c3ff94e101ca158a0f6c56303da2edc1fdc9a5308d07b65c48bc1177a5d94428881501c2158c3ff81d70cc64b4404f87451459075e2b18bbf03da075c5c480e5934a03920ebc5630ffe04ac5dc8bc10b8e473c246950702962eec5da863917661eb41a982ff03ae231c43c88d1064a0fec4d283cd19ed07b65e08bbf0b2e2bd2072cbb1113a2bd45df87950c76158c3ff812b1772176c1e881bf0cc64b44abc8bb30e8a2ef45dd80e50cbe144c257850b117e231446492d310a6075c923852f03da2f0408e814b0be625ac94885b6913b2ec45df85630ffe4b442cb95790e8a2ef45e08bbb095e0b6c2888513201a2ee22cbc5630b2e55e45dd4597977a196c29885630c76475c3d492d10e8a26945d884af0b2e209445f8f748b2f196c29885df0ac606fc5c491cf0296165c46b88151ee9226e2fe89a2912f190c4f84893a0923c24b93973891175ca410c4887957602dc5e6418f94823c040c790429063182ca96461185e2162a2a7c03b00726292262c5c70d910fde30186f306831f9c41842fd8f2e18fc9288937127a49c4409977324561f4a135c47d07ea0d441d540c590fe03142a78674818b1f8406284c502b60bcc1a040c58fc2593406241ebae6e16ea062c7e10062158431a826b069a19dc062898d07ee1ee417e86bd045e000cb9e83fd0f8e20fc1e880df150647f430881ea818b1f8401886770ac209ac390865d018a056c1fe9661109a210473880af110303c407f40c58fc218d401885610a121af409986770cba09ac0418089004619dc31a83b302b60ff4b308643109a210473395c70cda16ec07880c48a9f0d8c329434186c608620b1c3db045e058cbd6975306820c0c07395750a9e087243fc36f06d218d236fc6d90dbe1df22d3c7c10fc20fa228ac5a7099216142be85150acd21a6c0e84d08dfb111c90f86fc90970ff496b8028908f0ff401491a12d7920f624c803f085d20d633094e68bd311b444b88dd0bd120be886858721e520861fd95e1253d20763d491d6801b0034b1e4805801a5df2262c00d098908fe006823e9003003444347e9801a58ca3f3c00d2fa11f8e00697d48fc30034bad4355801a0d523ebc00d2ba11f06006961e8f570034b0747a5801a2c5a3ccc00d166d1e460068cfc8f1b00346244767801a2d1a3b1c00d1c0517a600685e88ebf0034706474b801a357a3a4c00d17cd1cce0068d8e8e5f00346e54723801a370a37dc00d1b811b960068dfa8dab003470246cf801a321a364c00d17051b1e0068dd28d7b00346f746b7801a360235ac00d1a851abe0068dfc8d5b003460846a9801a31e234dc00d17391a1e0068c7e8cf700346324679801a316233bc00d18e119d60068b6a8cdb00346f24659801a377a32bc00d1a1919560068dac8ca700345ab463d801a36da31bc00d1b7118d60068d9a8c6700345c24631801a2d7a312c00d160517960068b728baf003468d45cd801a30da2e5c00d1a7d170e0068d388b77003469345b5801a35022d4c00d1649169e0068cec8b3b003465e458d801a32b22c5c00d193516160068c228afb00346634567801a334a2b1c00d178515860068bf28aaf00345fe4553801a301228ec00d17c514660068c0e89a3003467544c9801a2eba248c00d19c5123e0068cdc891300346054485801a382223ec00d1ba1119e0068ce8883b00346bc4411801a2f4a202c00d1b0510060068d7e87fb00346b543f5801a2dfa1e2c00d19090eae0068db2874700346fc4387801a37da187c00d1b490c360068d7085d7003469842e781ce098a16ec2dd17ea146c5ff42dd8a3e145c5fb42bf8e7e5ea2088c6630d2a044434942b7a6be39a2159c7f925b90a863da875e84bb5fd4b5f423b84762e7c05d8ba8847702dc05c8c94845729ec7c241fb8726516a0eed66f2de9068618682ad055e3e620b7c00d2c3e5d3a0b4c7f9115d057e2c289fd000504e62c6858b0b061f72098c00d1a1a542c6a0405380a600c208dca51128e15ba07bc6cf1ebd00c602a80bf0062046c07b82dd26a64f7c36b84991c6a259409840f7801a00c408d8055017e1d9c528975b01ee04e409883c482730a0c1be40f780aa02fc08d866701ee0aca08dc055017e046c09c815f05b904e608d803100aa02fc3b98767026e4d4c2f782b6826f00343d097d10449046e0188055017e17d408d8139037206cc0b5871b06f9046e00697d10f4244b402a80bf0bea00c43b3871b14a20df40dc813907e900c60fd813703620694018804700aa02fc0b4837d0112020c13b82590eb60f8c17183a10536046a0b4ca510f721d5c150415f82724d4cada85ef27be05a44d941378062) (ReplayFast.packedGroup 6 0xdae30d989086cb18e45ed418f8c72300405b8d348307060c11f4185948206140c743618b3a13244a484d0860f050c17483068617188c3484307847e412417ec2fd06d60d9431a42fd8ace0d842ce42e985d21894329812d0d910ba640286710a390b3645b880283af2f641668be90aae0ba45c991cf029619940eb8bfb0ffa475c3d482fd15fa151c5fc86450d2217041b48bf70cb61f7217ec2cd17d2155c3fe83b505d22e4c0eb8bfb2a0e3b4c0f88bf929f6537452142e983ae2fec1668be90aae1ff48eb87a917b21e5c1748afd0a265efa174c65d02a217541b487dc83af0b345f4855703ae13f40f841d78aae0bf42f58bf90be62bf42e082e917260b345f483cf029e20741af879503ae1f4a17ec2e9059a2fa42ab92d10e8a2e4c2ab89a513022f2c5fa82dd04622fda174c5570cc20b345f491cf23ae16ac8618bf52a1e18e423f42cd8aae26941798bca846312bc16d41f1846236ec39181f12a2234420f8c72305da07c2118c723134a0bcc6ab41f1934a355a0f3c42d314e10aa0f0c1c9059a5af20a6c8fb0dc605f42af84b50859025e8b9916908a645f2018c02b07fa00c43c6800d029900c604b802b07fa1eac3a580310ece5ca420883630f2e0ed4b4a869d03e2223c3078873054e19f449d8790812f57ac01583fd00621d9cb94841106c61e5c20285d50a8e1adc04b81e1128624c4b4892f30fa618fc39587a9083a4e1cab4876b0eae079c1e0886f019a511ca1d88a283cf00ac12c41e180621d9c01583fd2e5210442a386b70f2e025c32685d50cd60f941b183b5112a21dc1f4838d04b20c541e08ec5023a0784200962b0182196c20e82632caa0bf204bc74b0f560bfc39888830d6500c601583fd06c61e5c1da8031012e10443c88643246625f449e8941071a21d440b831330a20fac10380af2d12107204bc03111dd00ae3cb83d9012e1d2c3a782ff03ce1d9ca8787910ff649cc20084110c8602dc2c786b7046219ac49093871db2026caca96752fc21e0c2c6802b09f108c6208878d2d0a571a0f3c0970e9e1d2c1ec87970ff610040f383ff0f1a221432f959d0a060ba420241e78822190c137409791161e341ec87970ff60fe42008097080a08c447c87672a1e15441ba93f70f2210441ca80b728c21424794883f0d6e1cac39a91fd24e2234420e81e709ca052c18683450ba210d4183830a91f30fe420284010ff6222c3c6976502a21754426884f108220e444c8ae908220bbc2c6488b87fe5934208888b0ecd23c63c682190ff60ff41e5814c918f19e4463869a91df0864b9b841091db14743a48e450d3523ae4e7858c91cf03144ea47d5804a508a18bc3e50cd61d6caf6426d87761e5476185df10860074409826d0fa9089e18b82c708a2091c38d822f1f1e3e0c377822701e6240ca5e93d31f0247bc7c3470b8cb61c2a095c7ff025523862f981b291bb59cc244466f8ac219b433785ba91b70ebc1dc85ba91b34dfc035942291af13241788410917722ec31a83ad0a3922ee1d483b30ac122262c2967308cd0b5616a92270d19221604b878d01c60f12432c5cd05da1e32404c40505da1ad23dbc74f05da175c1a986568e9f1d2c1a982188e4319dc31a85612fee1af2054c3e5052a1e6c3ad80a88deb1ea43cd40a981520b8a170c1fb05c11afe31a82f70cad167e01480e307f90c0637d82f70bad0a1618082848b2f18e445d85c289db04743e6426fa4b209ba213c5cd07fe039219fc67907fe1472173c8bb01760ffc34342918302072409284ec848b2134427887d0642537c40441bb879e06fc44282912ea904e60458268823f47f44468726804b5d2407495eb14ae04e49bf82e7004a06049bf95eb017e0c5c1f082c7038603143cd83f70eb65f8c19f854321aa42dc865924d0dea01841e181fd023e218c43286bf084e49b448c90c90e9e10d420a4139abd602fc07480e7018a1e6c3d487b70f6606ec2b085b70c6a19d409c813302761e5c10582551e5a561421185bb0b82032c41941bb8f361edc3ad866b01d20f840dd8593249a167c12241bb85ee06ec3cc450587d618d209cc0290cda145c257865b0c8606f41f080c5246607fc49b829524e2222409c85052536141a23bc4af0a2e133210fc21f0ac216dc325866d08eb0eec73397410c69087e02986750c9a1af410f87210a8e18d210fc6750c9a21acaf58673043d0ce619c844a88d711ac23b84750b2e3d3246ad2a325491bc637882e28abb050c2ae94e4919303ac9b148c7ae521e92462c58b099219bc24848c38cae14743378654917702ec05b8552916f0a8c31c80b717e918ae315895b00924812459cfc32372132c8c648af8212413a456c715115922a69f18690913b457c8b584591e6d0d5e1ab83610e6521ae31a86bd12221bea429c5e5061e0d8432c48318f2e0c3a410c609049a46020d1c1a304311fde33682f3083919c6093863c8c7302e405d80e48c230bb430845e98a9217a22e3c6350ac21bec29f86bc8b6f18d42b0977b0d79168eba786528b3f4a3c92487f68b2f11dc22e8f5888ef11ac23a847308b63d3a23ac47708ea19c2235c86b229a11e423191b0841b186ca38419186de266a0c5c46b041a264c4ac41878b3e60ba0c1c18b030e060c0c8908c830f3c440c38f0088d708342cb846b08a63d3a2cbcf4708be463a2b1c61d2821))))) (q (q (q (ReplayFast.packedGroup 6 0x508c07380e908a2070c22480bf2c025c3c99e81a10ee609e4456924d0f1260d40f0933f008a1f9c2e880f683430f84b3a97e10386095c19d84d309ba099475882330e6d041e9c18125106d009e01389a52e921f8205dd1f90fd5025e12686090f42050c3f382e920f5009ea118451004e0e3c187935a804f009c05d81a1284603a422881072cd6512c01c8096820f06845518107119e508c07380e908a20f84044871900460b34b33842f012e5aec4dc42cd87420c144694097804e025c27841078342009ca1180e908a2026404996af007e13c41668107012f1db404b4107929a041c7d8845d1f550b3695484b08343009ca11845103420c2416641a181ce03a4c1a84e7008a13644da8022804f508cb378773004e11441f081c30cd6257c184937f1416134c26e92290c5a09542d784232b11009eb3787710ee61daca1180e908a2009c46f96ae804f11449bf8a8502965d2429483e1214e0b5c0d082e30742009a0d0c223315606842dd85d70d761afa16bc3e1249a62ac160402788a203a41f081c307860e9416b8285051a009c134430f8cd20a8212bd7e12cea11aa0c8c19106e20db41ae8b588323064412b42cd913a570c799845f22b90a965298101020e3daa136c631069e194a12ec4a908d600120b1c37702c5086e0e1862d015607da0c5c4a503160012104c33b000907c6205800483af02ac48740cda4be014a05dd0cb219a117486840b38bce001605980cd1cca07c46ee80bb03ae196433187f90fe61fd496e87a90f6a1ec43a980051bae2604294820b0bd617cc6ed8b61127209b466488ad0ef9001606680b303e2377473286590ff2198c3fa8753000a37644d28d610e8a4b7405d81d707760bb44588d1d18ce328c49095df06fe27ca0f8c0cd0166196433181f10ff214cc10480bb03ae033405983bb1cce20fc9388659134a3764af18d6083e307c410480bb03ae033405983bb0cb2086c6338e67107e49c43fc89a51bb203646b0865b140d086e05980cd0176075c10484bd03c60972104c0b3019a0a946eb41e19cd65e720c9c1752d9613fc3bf97d2819b0824066848d0412033410d80bb03ae39c420982cc819b0d1410d80bb03ae226410487fd0176075c10d8209019a07840c985c10bd6368c6cf8345061e054432e80bb03ae086c73880b71a060ef410480e12eca214442788151072475c1ec92d10f521d14966861507de142c1a6964a832702ec0eb821b2d7e3674b5e811d019a07841a2830f0412367c07091d7070e14d40c99204870f368c0a885d520761a8484e4345819a08241878b4d0176075c10d973d16de39c40579461165e475c3fe80cd047e2694294881908f6261c1d8834d017e56740f8430f819a2c3410d80bb03ae2264627421b861e0d1410d8c4e868b08241a289a5107e47f496b821b1a910d1610d8d9e861f0c3c41f8209239e02ec246834508260b3423f4345a3ae1ea496887fd019a044494985110e8a036c8e7814b017602fc2ea96df082637cc55c81cc861f0824066823f091a0334586883f23fa082406689a516da4b5c59f421b9092250c05d923303ad082606685e50176075cb94830e82ab5e0cbca40cd819a08243fd86971a05033606687fb043653840aa421b8412086c3fd8697185a34bc72281f106ea026a10dc0cd0ff602ec0eb8ed71392541c7698d2f03e21b3469642098176075c1db82a3019a4af41bc837503e20824659821b019a1fec05d81d70cc217cc76b8eb9189e36746cf82eb879e5a1a104c0cd257a0dd40f88379069a02ec0eb83b705461fec17f82eb041214fc10d866129c217cc75c95131bea1cd444b421b8cc6475c1ec89a52a6e5804a07821a85d70dd40f88379019a1fec05d81d705d614fc66c42eb9da6538460d8e4519b503363fd80cd05ea565424740bbab0602ea152d5790cb102ee05986592af202ec05995831bae0a946b08dd90a2e12bc3318e650ff200543fa839f18cd0a964d280bb816619641c380bb019b543c17540bb8e6a02ec31f8831257224fc45c94c3074502ce0669579019a0d140eb80b3054a00541798c3e81670a941798d6d016635221a2c2a5068a59ec424894305e648cc6a44345854a0bcc6b6430d8ff2198c2cc42a5934a0332116c37b1e1104a6b7a966a819b0c3418780cd03e20bfc1e383e700a6214c2f283a92d2a2234447889110f221cc40982a50dca04a411686f505fe1acc357866705424edc0a593ff26b613fc2e088310fa508b61f3822c825347f427286a8819b0c341a28129070e033417b82ea82530f9c186830f025218fc17b897b05d61aa41e08a77114208b21a2c30d061e04a43268345070e18fc17b89bf05d60474a164345861a0f9c02984b510a617941a287b90c0e071c8674345868a0f9c186805302520f7c4298831096a435c075879f0416108445184f515b61fca1a2c3e7061a014c09483df10a61ecca1d83030f1e12d41a2814b07121aa453b89830c0e4b0a094c3e7061a014c09486e5061e18ec4df430d89f20f1c1e483cb03e20c343ea86a889f3075cba7830e896b0d3425a86a9061e0ea4513888d23fa1396b3983a2896b0f9c029937f2fc61e6c1164405896a47a420291ec896b12d43de87c923cd12d68f587bf23b910163e191e482530c3c37281290bc900560ae8014872b172409396d12d8509766eb825d18cd) (ReplayFast.packedGroup 6 0x115c22a4459aa32115e30d899929ae249222ac6632b5d114e7fc8ff507123fca228c0e1088704e47fa43118172038428b810b104e20a48fe884115ca561a185c0850362268a0d5c03f0856066632294e282b30ea41cf9198823f187418540d39ace0bc46674085834a4dfc0d280a506ea047c04282f90c690216052837501a6014c0d881a5023e02140d581990ac219dc18880bf0a121af432e802901c200a422187b302b21264b97857a82b3190c17a85bb0486056433680b9143a0d3a227c82f211d110e0af885b24f203ac206431186ea014c2b081b1035626342b787b90d7a216c096878083330694052837505f2047e2ce856726fe161408f888881a7029418895eb01a616140d88467246a1064070811b1fed034e0528375062257ac0d881ab06ae48d417c8677005203847fc8ffb01a60662188c0a506ea02fc02981a5036206ac221856706ae18d41f89051221a51dc85583111192443a221d37f08830be4130c59d099216fc2c240d39192034a098c41307e21d7a069c57b0a6a4f0c91840a586fa034c052834d2a1e0bd430886570f220ed43cb8131127a21d4409979104c21f443d682670d6904c6a878657246604c492e80e481a7034c05286fb2a1e0bd42eb443f91ba1a6a069c3e706f902961be859d014a1324a8797370b150296a8781a5036206ac0e083bf314a153c02a940d017e193c4cc985b01a65f640528ad2887b1144388440f88a2103a20ac451082910de228843e886b114421e400588de0012212c4710009108e236800480ff01fc002441b8a3e001220cc51b0009104e2ed8004881711a400243fb8ba600121f8c5d100090fbe232800487bf118c00243b788c200121d9c45f00090ea622e80048747116c00243a188b200121cfc45700090e2622a8004870f114c002436d886e00121b2c47900090d76239800486af1c3c002434facf614121a2c36307f502c62f980b0853b1d6c14e433b852a137a0fec6f703f907b6a5681ec863b16bc30b430f8db220f2165c3cd05950c26321859a860b02ac56842d7acde0fc20fec061088207f20a6c7f913cd0146322866100a214d490287070aee4a94003814c859b19e43d291c70d350b0e33b863500521bec33a85610cbe1ae2136c35704d90aae31d86430a310a86018821885334dac29a8a1484e71774002415f82be270a12fc25f14b6305212fc0df01c2329a12bc661115101f603e8004849f221c31c8cf4849b1f9c86b4233a61a212a10ac66d05ee170a05ac0b506c907be17b984883c30bd417c8d1e82ff06e40bf823e830706cc0c141d5b0ce213c41c85d506de066a0e5c273095600120d0d3f90df9058600289cd21d904e621a8004822f097c2c5410f81760ecc09281c90b2e5d040e540fb8baa25b205dc0fb021e0ef405d811714da086208bc0fb0176043c1de87fb2ec20bc42ce40bb81f6045c05d410f817603ec08781178e660f3c1e686792e920862087c657021e0bd42ce410f821e4e9407d410f8ff603ea05dc10f0cf219ac08b8219077603ec3fd8eaf07561d143a980e305da195c09c86552d7e02e428b8ab7108a02ec32d882b05e2001431b810b0b3a0fe42b980770e3613ba09cc0fb021e19e408b82190cd63abc176865710320d343a987fb0776060409c81610c7a075400241398c96045c10c80fb021e19e41d580e30cd63abc3a987570e8a1fec9c381c303020ef440c874102c2001405d80af05820b0c09c88412d7a0474178859d04260a6499e87cd04c902ee05d8e7082c31d0429393870efa1c6c38b824f070104e645f87410756038c3fd82c12c82001494f82f10c6e16741098572822f043c33c974901f5043e1d580fb2b0e2134420950f28c2195a07dc1c9117618d407d8679018a5ecc1d540fb83924dfc0a594230cd60f9431a88bb03461afc3ad895f004a49343d4873304462b62013c3e1254623541c7935b2d81004e07d8027000a149c0099749018a0dfcb224013ae92009c002852701f619ac4af9601002603dc06283e1267a045c09c810f02c217ec3f3917882c3043c2fd87e71f6a041479e410f8a4e57a420c87e7021d045eb3a97e125f60df207dc66b019203ec26d84eb07c2219c08b80fb019213a43a08027000a149c46780132bd226e4a11411781f6032427484db09d61cf439c8027000a149c0e1811704ca257a08bc3e1022e17f443341178e261d640e1895f01ee18b4384818b05ca00e445e82550a72180a07dc0c909b613ac0138005038619a407d87130886078207dd7c70415032606480f70192009c07d8004821f45e40848f3c81f7110c29385e08027004c003816101f503de335844f12bd03260d080f7019207bc4d28027000a149c1f081c30cd61d6ca11895f05160aac46c937f249a2a9499f9601267a043c08b864f063a1f343c386032bd107be13480c98342009c002852707c2001c20d80c90072032caf485a503de274c0d485fb11d21e843f39749018a435a0d0c027000a149c1f08669034207844a881f30836128c2d5898283c3009c00281a10a4e29944a841a18072254207bc027000a149ca484027934a009ca1180e908a20f840e1866b2e92257c1bf837d2cea03dc15087b102ca215c952820b2a3e186c313853d0eba1e841328255115a109410a86e881ef19ac1f080272e920dfcb3a97e1119e0df44af875b2cde)) (q (ReplayFast.packedGroup 6 0x240486483a1084a432c24390d082bb3c2c789839f1e1904d604e80f70d7e014c09a82f701ca16fc2e6413584b2014c09a815b017e17bc2e3413581ee1afc12c805302b623b40b7805681e72e941788bc8814f198cc1a94f30d26191c47a409d81e6014c2f985f9014e005c2e080f7013a04d403f8f16826b04d465882f3134a327209ac09d017e057409a89a501a504d64a48135170d05766678949174903ce053801701ee014c079815d05f21e5c31a415d8f2e1672079cf1700fe09842b340a7814e03cc3eb86b1050903ce07b8017014e1f5c14280f302ba1d6c3eb88e330f1057614a87712a665f7c98e947d058103ce3d080eb26c617bc2b4838f03150376bef80fe814f17e43d04083934a322a00bc08300a617e400b80f70f42027405392352001029e08080f9220e3e4c29482b6813b4c0417c89b08107005c0d880f700a6110406286350ace1e5c1ab90d71192434200bc017013a0314041409d8bde03140d887a10499020e0d881ad2092069c842810d002e060405f80830bfe150c1238349219604e404e90d10502428c01986d721ad02761cf90c925fa11a486b4083800616449fc80170362031486540178112020c0d881a7035a17e42f98053017e051c0ae86850d1619fc0af818714ba005c10c8f9701a25e0c05390fd305e18b200bca5d073e096c07c80171f1e423c06897830b22029c4608002802f03e412394070502005c7be9083210203541518f68802f0db43b7801721a642dc34190a2802f03e485a801720aa1a0c8234017821a005c07a809d01ba2154bb780f326863e0a12dc39f048e3f7c7ee8ff11ff6501c1408fef1fda50cc43080f4830f14a40ae415f8106051c0ae867f0d0a17cc05f80530bf202240d3815f0d16061c10cc0f92009061e34585c1114a13847cb415f94ba2b347f9908701f23e1c0689783014e18b40c395890f4505760d3814702be4ba42f980bf00a617e40448083048e06c40d684492af22b34068809d02ba0db410c90cd209e437c086839f002e440414090a8843304041c38ff282bf422c0808fde82bb43bc0808ff4828f03dc4d280f082534c1488340f7828e22f40a3821901ee0574949812b0da204a20aec14702ba023c0448a9304321994861825b27f2057c0d2425b8cca1fe41f287f50ed21a520f5c42b0349057610c8665152602fc86181472a0e057407b825b05e60be45d08c9f194a02e40f588e513ca034a0f5c52b194e0adc9fc81ea84b7051c04280f70432541cad58665152602fc861815d04b62f246b18ca101720af42958d65056e4fe409c8fab04a23e8a15ec90b0431096e10c815d05e22e9433290c3199602e41dd81bd152602fc0a380f7199a196c07184af04b614ac15b93f9027204a47b7425b8432199454980bf01ee239415e80d381a60bcc12d4147843219940ae80f703860c7419281652bca06ccb7a97a103ae051a192c31d043202fc44d805b2846028c20f431d863a086433283e52ce90c7610c8325017e199407b81c30ff2226cabc83e51da60c74b2798350d0a107e1f88810864b17cc92b41d78c8a14d4a8f81d70c59086607b82192a1e068c02388bb018a00c4179856113c206f4a8785812c9a4dfc49086fb02961e5c17f83cd0f5a0c94001887b2c024cf4bd5421981ee096420f82ed005700ac10c441f81ee09643c8828baa8a1842134c1a5009223da07bc9a501ed07ae09c8f88839f07ac2b0413b8c6a158406285b70c8648cc3cb8475127a2504b2f866d1026205c08e81cf0e8239c41ab80af0fb20b042e0813a84bb0a542c480252d41058e399977b0d8d04eea59883281ef123c40783e103860a2c0b180130cd603dcba4966f28464dfc134895f11b21f9402980c51176039cb8796012fb64cf409d8301078603542cb88c30cde5cec1e383a51c520bfcb96413b89760224758924d04ca194409d857b02fe107c296825c85170f84b26866b2e9259bca11895f0fca0a2c9268284891f593424744a38946438c1d090f289470fbc21290dc89333e241f78f8e891f203c1f088bd0cd603dcba4826912be59d40629601267a08ac78490cb21ae01143f390c90bf60e82246c661147910d6051931d12a203ba20ac6a30895103e04780848003105420780010a2e10d223fc6ed0d8a229c484843c88e707bc23984798e5e0d641e383af0caa1e5c1f4974f0d3a223c2a9862f10e60f04a8d867c88e707bc1f387f70b260be424842d38c8a17e422a41ef8b8626940f742cf88e60b4c167909488e73f841688fe884bb09dc13c825c88e31754574446fa5ae172a236c0f11dd1086e10d80ee88d701fc03e85a8867f02ec19f44698f2e0eaa230c64908c11196465804f824e013a231c7a11e2d118602a9519017d117e0c0809900fa3b7222ec70530ca03fa22dc45718da116c61995110d9d116e176845718da31143678149173224d479644578d9e0bcc22b438b871631b417c8c1e88af2694622438baa1e307c17a8c3284eb16ec2eb86b50b9a0e2c072417da84a09d4380817c863b4dfc06c938728460c74291444f8c8a2802185d8ad0a99069622e90f3221a0e24871415f90b210aa042c30b010a06940d8845727f2116c34a80bf0a52057c33184550c8a2b3422e844f281e1da44ef960088bb11741db842321b91176878839f21c1116e3fc808488af0c2c04281a50362) (q (ReplayFast.packedGroup 6 0x4d609a800507be0d9480c92a9203d04d680e8425074240d495490248257526c48086a3254a04ac81a83ef204904ae1ef8365204d045e816800507be0d9480d9023272a40ba053c29509c229c49af83930e0902967b68f7108463dca04ec0750da2027403a80f7257a1ffc04284612a2200ca04ec075013a4af2001c00325861f1c3e2910c813b01d4a888075002e113c04e8379010a1e84052801701ee3c5c51481032cee4c747c9409d86f2021404e80a7022e1e8478b8a29020620347c941178a2601d2053c075002e113c052c379010a01d498087ff025601fc78d409d829201d602b950f00ea029c04e83d5026a49741df83ed0fce1e8491f80a5044a3c5ca66899d022e42c209ac09d00ae0f54053950f0ff604d41bc80a507e60e5c22e8e5d0eb6057209ac09b00ad04ce308858d05ea1e4205bc02b0f6e0bb407286570bae1e5c17f9724813b015c04e93a8814f029c1768057016e056c01540b7814e0bb417a8057027a1632053c05701ee1c9403a811d2a1e173407286572d7a20fc8fe846f0f22056c2c585cb2b0e1e5c1b3838d2e4901d602b950f00ea029c09d802b016e04cc17a859d0afa391413388008267543c32b85d71c8a27da05bc05700ea04ec01583d52a1e005c07b837907da043409980f700ae04ec03a802b07aa0de41f6810d0ff602da086c8ed04ce1ab205bc05706f201d409d802b048e029c00b80f7016e518441f91fd04ce23343ad8e5d017e188430c88e328ce04342bc81a1026904ee03a80570056056c02b80750e4a00aca878017025a04cc17a97370b3904ce32b82670ff623343ad8e5d017e188430c88e30a1215e42da412d81ca0bd426440a780ae543c07b85cd0f1a19e417a83d50b0a0de41f697370d3501d602b950f0515015e00b80f7014e014c45d825903461f5c3f1813b023a061c33b856107fa0f4406f812d0d7a04cc37d82ff043e059c1a68057017e199c29a85790aee0cc49b6814b00ea07920b3c0a70346061c07b801704b21f5c09d811d00a6158409686bd02661bec17f83fd0cee037c1e887e3117606d40a581e5018a01d2099c3fd00a6158433b816706ee04cc48981b9017e0224a45884d10820d3c4d3866c830f029c0d1803185e600c209dc0f7014e04ec0afc2f3054104ee0298677108e1582053c0a7018a014c00b80f702760f8c0c380bf04320bdc17c827502be145475886210a6e1eec4af41878eb60f8c06285350cce257c3d4815f0cee158431a821f039e1bec184924d05fe0f3c43d954082bf031445d87c10b4e223444791fd087e5d3c98983090c96195209dc15b00a603dc220828500a604ec2b340a7818a03dc053815f0cee1af431a954d2e7a0e3441f91fd2b0e00a20afc0a7018a03dc0af815b0f821f9c4be415f85f2031407b8585079621a2053c0c501ee014c2b0851903d21a6a00bc0f7002e17f42fa85fb00aa029c05f818702be158447682f705f203942c984c882bf005c2fe85fb0bea015405380bf01ee061c0af86350cf21afc31e82f9135216742c9873282bf005c2fe85fb0bea015405380bf01ee061c0af82f903431424268845b2a02391436341878346057c17984110a121ada0afc5610a121af2053c0170bea01542fd85fd2a1e057c404802b05da029a0afc187002e17d402a85fd2a1e17ec0af80a78b6a029c0724187802e17d405f415f85ea1fec00b85f500aa03dc2fe85fb0b82057ca80930106c1057e17a88ed016e1f9c3ad83611e521c6cbab40a78a12195a04ed50f06f218440154017813a005ca8780a706f218441ec802b0ff64ee472e875b10450576b0c82e2826b02fc2be87970ff6556472e875b08fa068411088e302723f12086c67928ce1cca053d3a9002d027600b92bd0be6015400b85f901ee0dd40d883790ffa4b448eb94fd0cc6029c38096012e1e0e64342940f04ca27fc07f97df229e10bc016405580aa02fa016c4a302b9005e016801701ee269404e868b01e25e1a04ec0f129e50176286875313bd00ce019852901aa2202019d8352db653ca016c13501ee02740298247002e0604062815f06ee06a40d781a71e023be408680331e1a061c789936f1e0e017437781ad0a8617bc05f88ed0c86086417987c10452218c416974f005a48b210cc0570c6908460758446835b1f9c231403383523c040d78ef9021a091c0c081ad1e260e7c1d48f0b1e1e08441388f0500660c8c19482c08067150c2b480331e2d084678983a91e1e0e7c7858e13048e06041448f070422084ca5b92b1063e00d407f8e8700061fb492680f0835b0434123827904fe3c1c782831f00061b5c78b82190fcd069e04e801701ee014c09a80c502be06bc0d482470302040c08480fd034e06b413c827f04b61dbc3b4915b034603c4355803084b760d4845904f21de42f4854810d07420c7c86f8003008a1b5c89991070433150c01941ad893206b425182d904321ddc126c75b01e1086602284e1264106b67fa83ef1ff5069e07e8109026a03dc04e8053002e061c0d381ad01fe3fec2128ff3293e0c8c27086a30bde4d7c22641ada6b601bc078852d2fbe4c0c7588741072628aa0d3d4f3306a4404a5c8425145e1dda0c3c09d002e03dc09a80c502be1c6413c818729e601bc19e9835053a4cca0c3c4870ed21aac17280310345057e27b8f090456042407e90cd1fe2) (ReplayFast.packedGroup 6 0x1d143b5875b017a543c43240bd80ea4e9411f802b018e08c4397865506be02f2063c47d075609ac05ec2ff076a0b2a053c78d05e21612041c59d05ea195a039d729047d01be1ff81e300db1044176842680d70bd423394cb092101863b585270a56144403087450eb61fdc96e80bf034600c4014859f095e196c285863f29fe22fa030c52b00ea1dac473404faf6e5c8a00fc0830509003e00f800f009e0a1405e825c809f269400fc0f70fae199400f82f305f2013c05f806101a61fe4653809f096604e404c80dd1ea1018602780bf003e0be43eb8c8b05e6003c1998ba101ee029c76184651085013e00f82f90fae322c179800f06662e8407b80a7009e5b3c069401f801e007c526404f82ea5b2c33283dd0c8a17aca8f853500de086a00fc7d71916003c19980f301ee029c332801f020601f473888431196013c3d380d2803f1f5c007866507ba07d43eb8c8b00c2003c19980f301b6007c66580b92d7e2114415810b0a2e333200fc7d7001e322c19980f3077619941ee801f03e501863eb800f19160ccc07980f7014e19941ee82f100f601846b180b92d7e2114421882b107201b405f806b01a601cc08580db03ee052c23840a382723d32039c7d70f4e106a036d6cb01b6042c28b8d6480c31f5c0078c8b066603cc1dd80f7014e01ec2948061017e0dc403680d30bbe0072036c5eb0902064a035c5c909e6351a030c7d7001e322c19980f301ee029c17885d503ba351a00fcc8b0e821f5c29480f7014e003c0a5817102da0e5406989890806098c0518754801f007c007852b009b0df4026806106aa1f5c03996e11e12031c036806b01d242dc84282530b5215f40a78584818f0134030835500e65b8411580a31e120a140078023018e08fc068807b148e15f42ce8fb309a1031e05184e309ae26d40764073809a0a14151806106aa003c00f800700e6031c7c2822b02061274249849b2fba224c86890c9219e5e2c85140c786aa2a94065804102fe08fc1838a410bda274a039c0070782031cb58822a809b0df43eb8285052a01841aa800f003e0b1c2ec8ff101fa03e47848f851c9a127424d9361007250ac86590d1219e42142e7804d0dda161c85b843726f2604a007c06100e60d54007837d136d029608090cc801f0df403080a5154a003a052c06100e60d541bd964480e7269403080a527ba508c0958061070606440399010814b0184052400f8322003c86640a583220e0c08b407380c206441c18073001f60cc052851129e6005c00740a796322c7c1788b3c814b04240c88f0880e7040403080730a225912039caa51fe1007e00f8383014a007c053823f00fa01cc78440a7814a01cc00f80a708d608b208bd0cd02123c22053c083014a01cc294801f06f61d04a7980a700de51d206ec07f00fa6052053d0cb219a0ecc78440a5803e0642039c01f0131018600f8051913601d200fc051003e029c07b923525d101460539835003f007c07b801700ea027402980a701ba014429480a50ed21dbc3b9814902ba03e408b807301e25cfc0b38f4d1e8a3cac7ae8f5b00c2132c15d81e103f649320b3cf0b07123d4208bd26b090e0b9477a8eed1dd60b4408b415d8292059c935848705ca04ac76d4149820603f40a480050342121c7b6414982063bc47dc8487030d029606e80a5020606a40ae8148835300141b28fba814b037440889a501e204ac05241a79eca108c7a441a1820600141ef8fb6830f0e847e1415d820610947dc41499f9e040c7ac414788463c2a052ceed08463bca00fc0f7246a005c03a809d00a6029c06e801f1916051c19c81a8803f01d429480f7246a021400b809d00a6029c06e81490eca1dbc00f81a72b5604ac4d6815d0149007e3b792351e3e62ac00f812b02b5052607b9235002e0b0478f98ab034204ac22940dd81ba48d40c340dd8106052429482c101ba4c220d3c957072649f20c3ca2528b2019c0a382c1029314a495841479916304c1728529029208ec0e64051828e029c00b8051030e01ce03980fd034d061e0c38051002e06a655181a482bb05741798ca501722e820d3cef100e60f7c0818f6e830f01440a380a700ea027402980f7030e03e409582e5039a068600f829505c1061e00b845280e73bc40b380f91dde0e24776405180ea014429a86ca80a301d404e8017014e051c0288c8b0c8a15dc2ba94b105821dc441a86ca80a349ac3228e2b0ef20e3c172801100e6198429a895b0dfe57ec02894b10b5a12ec26a82c10105051e0a3807482cf3b7c77083891dc505766668ba5183232fc66583bb05d5052617c82f503c201fc690831101c9029e05380170292003c04e837c829300e4b3540a780ea0274029801701ee029c0428039012a4d7c294814900ca019c0ae902d2016404c7f3841902cd0576034815d00ca019c0c38fe520460e242c3901b017e12341874187874610647f19007201e059e1288319198505760ae8167205e0e8c813416786ba0edc811415da05a40941d4903482b7056c80e9025073e40d20adc15b2032108c813415b87120edc80f411781a607c46b182f91949029e08b8075013a014c00b80f7014e4d7c29494f2814f04ac07e8779014e53ca0a4c9a50255029e29480d5014e3c4409dcf0d07123c2a095c25f05f2257208bc075013a014c00b8ee90212045c294935f0256)))) (q (q (ReplayFast.packedGroup 6 0x50c3f39056814f1e84174814320f5028621d850f14ad008e33583e5038608fc05e80a72df2008cba49420804708fc05e80a714ee070c33596f9096e12fc33a80a1004613c406480c0804729dc1bf81c30cd65be425b84bf0046002c3d880cb13164dfa065c5350c962914c4686d72fe20a3c00740a7847e02f436480d1014e032c0058412814f1b2405e823f01a219d405080cb014e104a068c66b07fe1fec757809704fa29ba065c7950c76031433a87db0f521e6c060c2f30ecd02f61fa80830c66031433a8653017a1e5c32d802300161ea409c83f1232a1f4c3069800817b194c3cb863307ea02f4303841902720fc48e58211235d02f604180a10cea029e00782f329221d9a050c675047e1d0417b8798810708fcabc80598ff6020c31883f50c6608fc0508767002601643d240a18ca6543c3cc8293010618c41dc83f50c6608fc17f879706a656043d281c307fe19ac9c380d90c4a580499e8757037a1b343dd94eb0d921e24438864b0c5a13b418a405980b2194a041d50f027a1d9c03dc2ed0f3101ce19395c680e30e4c9d3406b801614b2030c075047e03542cb8061021e01ba030c8852ec5017e02f800b017201d411f80bb024a018428b802900ea08fc05d81250c8226fa030d04f02aa3e2a02fc66d05ee0136239866c80474e1c3b59568804309b437d83510c69006e3a986da8017013400585270a5601d411f80210036008c1ed805f050a003c17e8295249a49f4b8d97df0b9e0e14115405f8a56149c005804d0042006c011978f01aa165c113402380ea08fc0d187f714a221fc05f8023082200c6179856080470fac41f91fd004622149ce88c6804755a49bf9423066e5bd4148401baea20f4c00d8023025a028446b402380ea08fca8788c505ea01ec2e685cb0622170a00dc07514ba006c11f81e300e60cfa00dc12d11ae0ef499380e700350086026800b0a4e14ac010802300ea08fc1df83ff039229443fd955912e202fc17788e3066e020c05381510f2e427a011c3bf07fe017c078802b0ff655644b88335040500862958527009a002c52e80750062008c01082850d3e57041cb829b06765f7c07693310c9a202c0ec402187b60f0414a8020804701d411f82590fae03c444283c1200a245447887710d5625e411a802314a24cb41fb40318a56149c005804d00ea003c1ee806b034600c4030406babd608fc34f95c1072e09041fb406184b20f0410f96fb03bd0136295806b05e60a84295806b07ce149c02684790429013603580710a560f9c026871b075e01d413680610016149c52e863f017a1afc1d583c1052a25dc06587712e760e6c91d888d111e1e3c05780c123fa22d423b9673081219e41f09627098e0e9408c84c10fcd032e1d787750e5652aa05ec52b00ea01ac136815700e314ac03583e700ea09b4030852714ba1cbc18087330c7e0f040389453040e1e5c1d787df127a250c43a889506260e341f440718ee20b5a035c52b00c2002c2938511017a0344035847d0e5e12bc038874b00be61742eb40718a5601ac23e8061017a0ffc33d865f01c21ccc293872f01a20bc4b30857d0e361fec038406b817a14ac005806b07561fecac680cb2fde25c202fc3ff07aa017c050406b81a2018405e83ff039214ac005852700ea08fc28883b505fe0d44069806b01ba0f540718687084e12bc17395b881c706fc0a796fd079e091206ec075047e2194b7e82cb109a1074347879080d714ac293800b00c2072405e83ff01a2034c03583bf00ea017c07888850ff60f64ac680dd00561fa40bd82ce81bb1fecaac958d0fe21fa40bd93d71fd5017e1df83ff07aa273c14a971b00be496c3b8973080d701d411f835105fe0ed4053814f2dfa0f3c165884d109e21cc45a887d2f2201ac1908223049223ac2c540d38a4e14ac03a823f06a20bfc1da80d100c202f41ff8763078a031c200863f07aa06ecb7240d18a56034c068846881a714ac3cb873281a31e3c05e87970ff6032e29585270caa01d411f806107fe19e432f92d9109a22d44278839037e12bc31f88250a22053c0708e53077e002c065958d017d032e29785270a5619540058075047e144429885830c7a0d6c3d7859d023a5dfc0cb872b0206133a053c0a701960f5405040cb8b0a0bd421340bd8a5618d43cb80750a4e08fc37d83510cda18fc10f806103fe550c1e0951a80c314ac2938075047e58c403080bd0df615840698634817b14ac2938075047e018443f804d0e360dfc868800b21aa091c17980bd21a61dc447340bd8dd61b0472a92b508790186295800b0a4e01d4757866b0cce543c3f4817b01aa165c7be400b8a5601843ad800b2a1e04ca005c061019614ac3ad876b0e8a149c01582ed00165d841fc950f074e02fc03785cb0e16170a005c06101960ffc295852700ea08fc28887450ed61d6c05e833f2c620374068800b0e5d037623e848901a71e5c137400b8a4e14ac03a823f00c214443a2876b0eb602f419f83b500560bb406583ff0ea61da407180d10e92175c55b800b02450346295875b00c200ac071852701960ffcb18876b270e1ea403a823f0a221d1405e833f0ea61da43cb80d1017e002c137806e80170ef400540d182a6196c43685d50971002e490938707fe0f642938a5d0ae6002c15f821326be0a24046891c819714ac03085270a22) (q (ReplayFast.packedGroup 6 0x21148fe882b11725984085861300ee13342048005026a4d7c7784043879629fc1798bcf0d32356a019c0250be60acc29480332ce647f4446804305e62f344fd8d58808700942f980332ce647f4446884d10820accb3d83af05e662645e3403381c2197c01282b30056078c07886630a521fe40df800b0a22010c5e48beb25ae12bc31f82ed04622134428882501ca1d1445a88150a5e1fd428384310066455405783890999010e01282b3005614a41dd86430086358c1758d548087038432f8025056600ac0f180f10cc614a43fc83d125ae01ccb43884d1a3e21040e880af006652ec3fa87b50f621da43a981772fd60afc1be40338cc61fe41c9839d03f61b8439d876505621fba015c1e3004a03c4294802b257a543c36880d5010a03fa015c0250a5208fc01592d10ea61d943b481e301e21fe40058061056615cc01987a10086026405081cd01f202cc81d40438a5208fc96887650ed2002c02180a101aa01ea050c3bd04260a5a021d2d1070220642948149039900ce294823f25a21d4c33186850086543c3d081cd016a00cc0c7973913890186015800b0c0a0094294823f017e054400583fb03c6018450d908c80c30094294800b0d9600ac968876903d500ae01292d10ea614a452e82d3047e028405f802b00c1028632291d725a2198c29a85eb00862b840be84bb001204fa030c0610016144403e815101424e74428884f105620e408580f30c720d3440c40a182a2018401292d10016037c5e796bf0172210c0e6883910320d340794061804a14a40308d7305da2ac203dc0b31de1018601287f929c200ae070802503c603c400586cb088602fa012c025005601bc12c402b80d601843a087fb004a0efcaac962b10be1d443ba8745023a0d34005810f0a2200ac32681c100ea0f4403d84ad15c202fc02c83fb2dd50186030802580ea0284a878024814300c403a815f108e01b433a407b85e20b6c23383f505de031a037d1fb00d50186ac18258804b096409987fb274a02dc015806d00f50056abc80148037029c3358a772c9a02841ff806f010601b401287fb1d5e543c00d806104fa01f40e380bb1132210c41c8130804b02841ff866b004a5b4a050c0a1001a029c007875b2b821a7c1cb82408143508c05380c52c9a008c53b80bf01b6057c31a85d50f2e0284336863f24a224dc49e802924e2204c32d89aa81435934053802314ee02fc0af85d5014200a409b800b0c0e01f454b80a2826f029c00696f52f4229dc050864d001e19ac1ee81c3026e260c3a395690eae1d4c0ab943b06061e1405580ef04c608d41a54157914605dc30084212b92062a09bc66b014e0f74b2783b082630da40ce40c1ad5e2a7205ec20b046e2a3a053c0bd012e02fc05380c100aa00c4006813102de0572098c7210df5030604b80c10c060d02053c7fb021e002c04b93b901360efc053840f026d043e04b85ff0682025c098410d821e469c0868f60814f1f9c30180a701831bcc262871c812f0304ac18667119a3abc53780972a1e018204bc7fb04fa560c03a809681831e843f380bd0182055c006867300a611ec2804157818202f40ab8053006205740b785c682bb1f8431a863d0f8260720abc7e10f4a19d436486c33039030605e87e70f4221fc0c090d706fe19cc4428500817b02f4af5815707ee008a05ec157017a0084011837f0fce1e8406088211d66002c8bc815d02ae02f4435802282bb1f9c0ae86c7090a18f41e38e3705aa145c15382070daa217c2da415d893e44143994157817a014c018800d018a171c15587e70736058a05ec3ff00ea02f20aac09908d63c22007c3ff001d01b60368030829308ec178824e828f52e43bb413b80aa181a096d19f228e46e481b8f6922a504ae059847a824704ec00283df21b9037603e80dc806f00dc20b411992ba607418d8456821f059c1ef8005232504361d091bc821307bc68f410386c6289c4bd888d0c16522207ec81b0ae21a8c07d8011254903ee3528421097503de78981471e2103760598f108153259c528400d80ae00343ea800d006202a446380c525ea22348fe96730ce602fcc3383f48153037433a400d818a00c432180a901ee00343d2897b0ca50036054803101ee003445d91c705420b3472183aa81ef19d433b86350466226206ed7290c6902a60118031015202ec9bf95eb1086052c05f883901f502a6b5e802300db049405d403180da1584018869b0a3a03dc393403180da00c43a494230ac200941798410806300c420880dd01ca01b42b0851d015201b42b0851d0d1a03de44691fd087d00c6036803081e70fec073c07d0335037603682f70ac101b6073806d01ba0432073d74900db039c34d806d01d31fec4e4406d80da039e06e874908220f3428e82ff037e543c07297bb109a5bf4244406faa1e04b43fd81d32e9201ba06ed50f027a0394176841081a7014c0688677043e16ec02986750d7e1d6c3cb80d30eee1444005807d01ce037401440e7815e0abc56481db1c5e447a06ec0e102160e4441386fb23fa19ccbb280be81a71afc3cb8285018a1c3438d871900fa02cc3ec8929125e480c41d97b9033608540a8875d152a02fa068c6bf05ee17343cc8345234a053c05f86730bad008613680210ce9032e3cc82f70ce9032605d851c81831e8417481430fce419a05ec7a105d2) (ReplayFast.packedGroup 6 0x36e452800081a7430c00040d1858a0002067c6cb0001032e2bf800080b7016c000409f813e0002064c1150001031e0fc8000818b101c00040c3930e000205dd1d7000102de0e68000816353bc00040ada39e0002054d8a90001029e0ca8000814b4ef40004093a98e0002048d57900010236a708000810f4a540004081a6b2000203dd2d1000101e6330800080eb19fc00040738bd60002038c5f9000101be2fb800080db17c4000406b8c8a0002031c7f90001017e332800080b31ff400040578a520002029c6950001013e3498000809b1a4400040338d160002018c6850001009632480008047191c000401b8cc6000200cc9a50001004e2538208801f048c78890f107424382006c71509290006000950f001a003c00d800100ea008c0369749016d003e00680012a1e1fec04d8075004601b40078373016e1fec04d837327720e5c1ec875b00661bc2007c0010ff6026c099813d07010036ac1800180ae003c009801900020dfc13b800d07b61d6c900400d8026009403180690032021c0008283001a003c4428ffb1fea09641d491fb00d63fda012c0190026000413b805706fe003400780a7004a291c98e82590c9a01c474d876123e5009602b8013014e003c00680250126002c00c800104ee19340ef92e907260e5cbb680f0804b002400380390b890006000801900260094043808d001603140188ff1086a5912018c0c5004a002c052400180260004053800d00ae003c01180c5017e05448428179265a0e5c3508ff10b122212012c0c5004a43340098057001e031426180ac804b0084000c0c5001a003c33b8001004a433403591fb05ee1732012c00f08320f12000c019048e004c02b8023018a029c2a1800b0e3643348688025017e1754867848b092e432c86486ed08fe1b1421e92550001009600c871b0016031405385ed12364b0c01285b306621282012c057018a006438d800f014e17b4961891b2112002c8668013010e00343268023031a0f1410085170d0e030c19540198026029c006864d00ae003c01180c5070a055400c867705f2161200cd7270032013c05f40198b0214d42f68a3f01225b842e7806900ca3fc485b90cb210a037c070814f03f9004e02b80c500260e140aa800b022d004e02b8023018a009403e8f0906fe004c054860701b9004e02b8023004a01f400998350032627c02b800f0046009403e80c51e12004cc1a801904fe3c14787841b001a3c54156804d23f6034c12c40199e1e3c4c00c83a9130a051c78640258026015c005871b306a00644c28777001e093200cc28f05120dfc11782352669004e0098057004601f400594f28027015c062800f1e120dfc00694f30026096406987652b81004ea79806f001b015c009800d06fd004e02b802300da03148248013008200ec7c28f0900fa041400590cc8027031402b802300da412409f801900263fc401280cf01f23e12012c00f018a3fc4358888480274c0c007c0570046031400d837f00a64dfc4e9800f00620a44064400f804a006c02b805326fe575418b956928460f9433580a705520f0402b801b00a60dfc007805901de006cb00970f00165244009874280b31c6c5084053804a029ca11937f00a600c44fc805e80a719a429a94370a49009602b802300fa006c1bf80c5014e3c2446c8024809f05e40a890848047013c01187a4809f194c1da83f501c2013c0818674809f013ca878798809f0bdc33a805904ce0bb43b34043833e013a017c16b005e014c0398043036d01ce017807a80a700bc03d811b00e500be96e807302d619842f98689016201e41a38ea12a3e249401d8627010200bc02940b1a5ba01cc34485f302d606dc1ba877300a6263405885f30366198449282090c4e1e7404040b18be605ac0d981b706ea014c4c697f325222942051c365000a46aa050c1a71ec1010e1ba8042812f17cc03dc5ef014d01e61bb808480e705ac3dc80b1131a025a030d2c9085a03ec2b8404380a60032017c375257900ae74091ce80530f3ca354025a75e5abc82493ab00d9008601289a500ea00944d2802b00d6078c0198043005e032c01289a50056078c019806b008600bc46d80210eb60f8c18080610c6a00a417f80e280c300944d2806b008600bc0f1802b00660342021c025134a078c015803300620b0c1e585a32e9e0322019c9a50eb6002c3fd98b304ce25c404d805900621fa405f87a9069a03241fd8078805700944d2806b03c6269409e800d23f600ac3b880d28057002c4d2810f027a0034339813b0c963974ad382170b621ecc310820b0eba207c21085750dae0692012c0250ff200ac0f180f12b06272c00580250a521fe40158461047e01f401982b3017e05440ea4033879600ac01285290ff2118411f958303c60dbc019846103c6538405f817b02a20cba019c0f102320dfc7f8402b83c600ac01980250a5208fc078800b00fa010c030895d1bc22fb477480b9141a3d9a030c043004a14a4019823f05e60f2c3fc8d73179e0eb4b3d883f23fa3a9c05f82b329c2356c3818d7a808700940f180f10ff2278a019c1e3004a03c400580330d9602fc22880250a5200ac01980bf00860f2c1798bcf2e9e3532021cd651bc22fb4a4586f9109900ce01581e3004a03c4294800b0a220acc2f98033008635944ae8de117da02e432096bf107e))) (q (ReplayFast.packedGroup 6 0x644b49401f80c6001405d958307b201ec00c800b01ca0244a91933701aa580401580f125d1001600f806300361c5c02e804501b203143a982b100090116031801b003e1c5c02e871b0002011c02281911496020a022c0630036007c38b805d0002011c0bd871b008a01441c1908480a3018c00d801f0e2e0174000871b0ac9011e031800b01c90116031800b01ca018c00d801f0e2e017438d8001008a4ea405f8019003e018c00d871700ba027c00080b502a6054417d845b18760f24c0e40458aca0e0a01ec00102f603c40a29017031211ea00fc00b00c61df200bc32d0786004e01280a4800b00049bf8003abaa016a000c051002e000405f8003000a015c009941300124b04064800701da526c91883f11de1004e04e803d000600143b7800100aa015c00f8013056e51dc160403daa8a091c1f8800100060014c3a87690ede015402b8013050209ec02380d5007a18e44598fd11fa601147d24047800a004c13d8281048e0fc4000800330ea1da43b787730e1a015c15182c101a204b402380db237a45247b49156808f40e40a6900b008b1c7c09c891e80270004001800530ea1dcc08640058002033c0d28003000a015c09e8acc800b000c02b8013000a016c09e8520800b000405f83f1000a0fc40228003008e551400c802118860bcc635404780423072022c07f06ae3d62017c063014d001609c80632379000e00b813e800301e404b80d30006014400081c1004a01d4066804701ba011496280a28003000c0288079000a2b34964808f00c600640f6802f1916000401080871d5d00be0018051000a165404b92c100c62b342158019000e00bc202932b25620a22047c09708710016031808c8007000c0318051000a025c0504003800a025c028800308660692002c147000a014404b8773011e216c098811102ca067c91280210616116a047c09700a2051c3b9810d00a2051c3b98133000a4aaca4997f30269001604b806b0a6a15d40288079000a1b5c14c4005812e0144002814913ae2a140094005812e01ac29a857501d6014403c844b254a00140e580110dfe015c99e87930b59021e02b8681016d01d607f8054803b0eec00e404990164ec2021c127008501160228049010d001603a808f1da2001475e408f86ca109475d40759c3e38742118e1680e30c6c2aa40438212010a037c07500e201bc04c80c7011e01bc03980ce818f006c039806f00d6018c0528769021e277c37340b5812208fa047c0c7031501d6031808f00ae01c40398075010615ac0378099016a0f4c1eb838102f6061205ac06f256215ac03a80b100e201cc04185690132549406a807d08be4d2c05a40758206023c03a8e9313d1040e038872d047d03f603580a4806b00c403a949d009215ac27084d3006a18b435380fd0226025c2a040f5806201d431680f506861a9c21440fd8092044c499985881f71d3403c80fd0206002400392a51c221a8c214855f01f503f607e92c8821304241d4840b20d5042683b838720dd02260448a4881ef0dbc1af8dbe81eb01ac03a930a81c310ac05c40cb9fea0e7c7fd40c7806602e2051c07900d64ada032c0f700ca10941b290e08143028405191dd084a469a05cc0b92382464c2128f50818718a406140b981720e7c1f78f488187156c4a240b99eca0e848d5409580a6023e038806f0186037a045c5390c09022600495bc810b0214044840b070e46fa044d191075246a2021c04320f102168e881592365019607b910d000a438a021d073073e41b201ec2050582042201cc07900d62912001c079012e034c01c8003011e022404b842d08561054090403b9fe63fe42118ffa807300e4001808f0076535c04b803d0f42103201ec08f012e01e429a811b033e243201dc0390006023c04b81a48073051c3b9885b21f900de0bb821d0bc5000e04b8037000604fa01bc09700f2019403489230c36018c02640038196010c042809703020254045803b018e06d4001803720c2417c831885b0846419201bc581006e1c3407085b3007245843e19166807317a48674037806e16cc8ae803922d900de868885b0ee60442001c097010a025401d81b5006e16cc42d8002806f021401d80c7007a032c021809721ba00dc8a1905d00731524010838a806f00ec82680970196010c0458039007600bc08e8aa321ba1b4c04390bb21e23e24125854901ea2eb442e80b9113e00da08ec0850116025c13440e1a2ba45b48b785e920c102560058094808701e404b806b010214d451e8a3f0236010c04a40cb80f2025c0658081147a5162065c0cb02aa021486540cb861e055487987cf061e025c0aa803f236e032c83a819f1246038424988fb02ad032e03c809702aa0c3c8db803f010a0474b3180cb142e055e3e591ba82ab00fc03484830129053681a885b2049052629a811a828f025c09fc06300a504864eb8535033e0482000d53b000100ae0158000827b0b4c0004015802a000209dc169000104de1598000826b2384000413388c20002098c4590001017602e80008247115400041218332000208fc1ab0001046ea128000822f075c0004115823e0002088c2570001043e0a6800082170c34000410586d60002081c1e7000103fe090800081f718ac00040f38aba0002072d00d0001038e2b1800081c3083400040df8222000206ec8ab0001) (q (ReplayFast.packedGroup 6 0x1f400993a900d61e8402985c1004a18bc1a69751000e0034083800905ba441a006cbd5003a362a005c5810019000e0058003000202d400783e7000a00041b782c8801704dc006400780360004002800700b2013c011823f275201ac3d0861f004a038c07980530b8218bc1a68011002e006415c81272d7e20fc42191fd1072007c0058c55038a0404014400b8036001c000800500b2013c011823f002201ac9d4834d00a6170430f802501c603cc3d0801905725afc4218839003e24d40a780030015007e00d8001000a01640278023047e014c2e0802527520d3405680e9029603540cd80773069006698f90570296053c0568934802f049445781068023006c002800700b2013c0358023004a1e8400481292a1e0352003c00d000a04fc00a8359078e01b400280810032018c479811901e20044003400d800200140064015800a000400c80630006014c06f88f3001e25ba009c007000a00040018091013208fc20c807d1e1d004620c8ff6801f1064003400d8006018c06f400b8166039a004c7970f15001e004800b000e018c0028001003e01ec05d860514de4a8496e86df0aca1c6400687a10f2e0212006c00500c6002c00380010012007c302807b14de1b7c05d92a12b061c640a18daf16a2010c5ee400b8122001400980090016003400c8bcf079200042de823e801b00640058001047e5b3c00280fd0a95002e5f68003000208fc00385c100c6001400486051bce4b7407b81270f2a53e411e893d119613ec20587a123a9002603180050129001e0318053000b002c0008057047e01f40028015000e015c005800f001a00249fc874d00c900360038009001a001402f81c300ae002c00093ff1f7e201c3bf8a972dea045c2dc985903050036004800502e657ac002800b0386015c07d936f001e001c006800100ca02641bf828c80130014007800700ae002c00880170856002402d401780d6048a008c00b0349003e00287690ee60362003c0052846001c3b2800500660362003c00d0062001402f800b0386003c3168021002e0004008800700661dd40138fbf041e095416f85a1018629e2013c00b0066003400780170eea52e40008031000a017c0e1862d00ae2a5cb7a80e10ab202e2010c00100160044003800500be015c11f8099004d005e000800b0062001402f81c30c5a00440038057047e1da43b78021002e009e0378605262257ac7df83832dea05040c240178002004402f87150e32005c4568729053e2702008c53b0021005e02f81c30002005a010c05f0386000404c8a970e2a1c6400bcfbf006e1684008c5370c09003e00294230156016a006c00507ae01641f9839700be5acc02b8545015a026c000800b001a1da4a4992bf2b3603bc54b96f50156504c007800507ae02b402f81c30016000401885a10c0a219cba8806e801b00141eb805907e60e5c02b80e90a8a02b404d81c30016000400680311efe00440168099152e5d4413b804b060a1682008c00500b2151405681c300ae002c07a8089025e1dd2006c0d500be070c11f804d022a186c03580f3002200340c782731021004654b811f004e0692006cee51dc60edc2118ee101f63b7a003c53d0115001600c80210056606cc0f800b0002015c11f807d000a00341b78006801b002c0008057047e02cc0068005004a0084015981b078203040338069002203c46358c3d005e40948aa81390ed202fc00b815a805f00ac010981b18d6002c000800d000a00941e080c100d200440788033088a0124046856d189a02fc3cb813920510036008800c80570164008800b0002015c11f807d01e200ac04c8ef6805700141df805907e60e7404980b10082026c008800b0002015c11f807d01e2015c00580011dee5f14141896114e240f4815839f20410046005800100ae08fc03e8005038204ac0088059012602c404d804122263c6c4b0803501320a0c0b04011801600040108057047e01f4002981b303e011c003c00b078200940e080570002006c0318f1b21b603041418011000e01a4222806102c10016005800100ae08fc03e8005005600bc0198f1b000a000402b800b005600bc0198a0d1f2e03e4002402f8016000402b823f00fa3c4450680f91f1900ae000812a800b03c40008057047e002c002807d1c963ba407d896127f201a442d8009007638440544017959a01cc01c4005805602bc00b800100ae002c0068099007e10b415f8004805703c40008057047e002c03e8f67141a3ba200bc0f10016003400b80cb1fe5005e000800b0132015c50680f10ede1dcc14082c11eee015c002400d8016000402b823f00fa11b2002c0210d01000e0058001000a007c006837f070a000c39580d7021600bc00c82b5002d000e0058063000600640788238801b00ac38d8003003e001400c800b000203c40068287151e261408581450549003600c80630036002c006806d026e0414218400d80561c6c031800b001a1dec001801f0036027c00c8001017e011494693ef101600f2022c003003200ac38d806301e2007c002801b013e000402e802f04861ecc05e86dd0f5208fc022804706de26c4820404786de2572022c0f1202e01c4857895c8007001400a801f00061cfc1e1813a8007018c00d80c526fe000406c875300ba0ac4001402b8032007c002806300360004645873f00ba) (ReplayFast.packedGroup 0 0xc00a801b0002001402c804f004608fc00580bf01ca)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38755 : (runProg 6 (evenMask 217) (s38755,get4 s38755 0) p38755).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1.H1 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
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
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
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
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [12] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6157 := (m.poolC false [6, 57] [12] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 57] [12] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6521 := (m.poolC false [27, 57] [12] 0 0 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6589 := (m.poolC false [34, 57] [12] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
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
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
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
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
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
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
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
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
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
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h24 h60 h62 h64 h72 h80 h90 h103 h120 h124 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u126 := (R u62 Z3158 62)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s38755 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3317,(R (R Z7079 u16 16) u80 80),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4268,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5158,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2290,(R Z5790 u103 103),Z2290,Z2290⟩⟩,⟨⟨Z165,Z3578,(R (R Z7293 u16 16) u80 80),Z165⟩,⟨Z1031,(R Z4451 u90 90),Z1031,Z1031⟩,⟨Z1847,(R Z5285 u103 103),Z1847,Z1847⟩,⟨Z2467,(R (R Z6322 u16 16) u80 80),Z2467,Z2467⟩⟩,⟨⟨(R u24 (R u8 Z363 8) 24),Z3773,(R (R Z7462 u16 16) u80 80),(R u24 (R u8 Z363 8) 24)⟩,⟨(R u93 Z1292 93),Z4915,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1994,(R Z5432 u90 90),Z1994,Z1994⟩,⟨(R u113 Z2612 113),(R (R Z6764 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z565,Z4126,Z7715,Z565⟩,⟨(R (R Z1463 u90 90) u124 124),Z5036,(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨Z2189,Z5567,Z2189,Z2189⟩,⟨(R u49 Z2895 49),(R (R Z6932 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3357,(R Z7136 u64 64),(R u65 Z32 65)⟩,⟨(R Z934 u90 90),Z4332,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1755,Z5202,Z1755,Z1755⟩,⟨(R u109 Z2318 109),Z6010,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z218,Z3641,(R (R Z7398 u16 16) u80 80),Z218⟩,⟨Z1091,(R Z4523 u103 103),Z1091,Z1091⟩,⟨Z1865,Z5329,Z1865,Z1865⟩,⟨(R u49 Z2505 49),Z6382,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z465,Z3830,(R (R Z7481 u16 16) u80 80),Z465⟩,⟨Z1381,Z4942,Z1381,Z1381⟩,⟨(R u8 Z2045 8),(R Z5456 u103 103),(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨(R u113 Z2708 113),Z6799,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z594,Z4151,Z7750,Z594⟩,⟨(R u93 Z1493 93),Z5074,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2219,(R Z5610 u90 90),Z2219,Z2219⟩,⟨(R (R (R Z2995 u90 90) u124 124) u126 126),(R Z6958 u64 64),(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z2995 u90 90) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3452,(R Z7171 u64 64),(R u65 Z66 65)⟩,⟨Z985,Z4376,Z985,Z985⟩,⟨Z1791,Z5226,Z1791,Z1791⟩,⟨(R u45 Z2338 45),Z6090,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z281,Z3683,(R (R Z7419 u16 16) u80 80),Z281⟩,⟨(R Z1144 u88 88),Z4571,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1931,Z5353,Z1931,Z1931⟩,⟨(R u49 Z2523 49),(R Z6566 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z507,Z3878,Z7524,Z507⟩,⟨Z1407,Z4970,Z1407,Z1407⟩,⟨Z2133,Z5489,Z2133,Z2133⟩,⟨(R u120 Z2776 120),Z6839,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4191,(R Z7786 u64 64),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1534 93),Z5096,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2242,Z5658,Z2242,Z2242⟩,⟨(R u60 Z3056 60),(R Z7000 u64 64),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3498,Z7239,(R u1 Z104 1)⟩,⟨(R u24 Z1002 24),(R Z4426 u90 90),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1826,Z5251,Z1826,Z1826⟩,⟨(R u109 Z2409 109),(R Z6166 u64 64),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u8 Z309 8),Z3735,(R (R Z7446 u16 16) u80 80),(R u8 Z309 8)⟩,⟨(R Z1195 u88 88),(R Z4628 u103 103),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1963,Z5384,Z1963,Z1963⟩,⟨(R u113 Z2555 113),Z6722,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z543,Z4075,Z7690,Z543⟩,⟨Z1425,Z5002,Z1425,Z1425⟩,⟨Z2171,Z5532,Z2171,Z2171⟩,⟨(R u120 Z2867 120),(R Z6868 u64 64),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z722,Z4215,(R Z7829 u64 64),Z722⟩,⟨(R u93 Z1593 93),(R Z5121 u90 90),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u60 Z2259 60),(R Z5717 u103 103),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),Z7055,(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3323,Z7099,(R u65 Z20 65)⟩,⟨Z894,Z4295,Z894,Z894⟩,⟨Z1712,(R Z5166 u103 103),Z1712,Z1712⟩,⟨(R Z2294 u124 124),(R Z5818 u103 103),(R Z2294 u124 124),(R Z2294 u124 124)⟩⟩,⟨⟨Z181,Z3594,(R (R Z7298 u16 16) u80 80),Z181⟩,⟨(R Z1038 u88 88),(R Z4484 u103 103),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1851,Z5298,Z1851,Z1851⟩,⟨Z2475,(R (R Z6337 u16 16) u80 80),Z2475,Z2475⟩⟩,⟨⟨(R u24 (R u8 Z372 8) 24),Z3799,(R (R Z7466 u16 16) u80 80),(R u24 (R u8 Z372 8) 24)⟩,⟨Z1310,(R Z4924 u90 90),Z1310,Z1310⟩,⟨Z2000,(R Z5436 u90 90),Z2000,Z2000⟩,⟨(R u113 Z2616 113),(R (R Z6782 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z573,Z4135,(R Z7731 u64 64),Z573⟩,⟨(R u29 Z1469 29),Z5058,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2199,(R (R Z5590 u90 90) u103 103),Z2199,Z2199⟩,⟨(R u113 Z2933 113),(R (R Z6937 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3393,Z7142,(R u1 Z38 1)⟩,⟨Z959,(R Z4338 u103 103),Z959,Z959⟩,⟨Z1759,Z5210,Z1759,Z1759⟩,⟨(R u109 Z2324 109),(R (R Z6041 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3651,(R (R Z7403 u16 16) u80 80),(R u65 Z232 65)⟩,⟨(R u24 Z1106 24),Z4531,(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨Z1869,Z5333,Z1869,Z1869⟩,⟨(R u113 Z2509 113),Z6418,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z475,Z3859,(R (R (R Z7485 u16 16) u64 64) u80 80),Z475⟩,⟨Z1385,(R Z4953 u90 90),Z1385,Z1385⟩,⟨(R u120 Z2070 120),Z5464,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R Z2731 u125 125),Z6807,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z601,(R Z4158 u103 103),Z7756,Z601⟩,⟨(R u29 Z1501 29),Z5079,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2224,(R Z5618 u90 90),Z2224,Z2224⟩,⟨Z2999,(R Z6970 u64 64),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3458,(R (R Z7191 u16 16) u80 80),(R u65 Z70 65)⟩,⟨(R u24 Z990 24),Z4384,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R Z1813 u103 103),Z5230,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u109 Z2359 109),Z6106,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z291,Z3708,(R (R Z7434 u16 16) u80 80),Z291⟩,⟨(R u24 Z1149 24),Z4594,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z1940,Z5363,Z1940,Z1940⟩,⟨(R u49 Z2527 49),Z6582,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z511 u90 90),Z4050,(R Z7551 u64 64),(R Z511 u90 90)⟩,⟨Z1411,(R Z4979 u90 90),Z1411,Z1411⟩,⟨Z2151,(R Z5511 u90 90),Z2151,Z2151⟩,⟨(R (R Z2808 u56 56) u63 63),(R Z6847 u64 64),(R (R Z2808 u56 56) u63 63),(R (R Z2808 u56 56) u63 63)⟩⟩,⟨⟨Z671,Z4196,Z7799,Z671⟩,⟨(R u29 Z1555 29),Z5104,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2246,Z5674,Z2246,Z2246⟩,⟨(R u60 Z3066 60),Z7009,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3505,(R Z7247 u64 64),(R u65 Z118 65)⟩,⟨(R u24 Z1006 24),(R Z4433 u90 90),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1830,Z5259,Z1830,Z1830⟩,⟨(R u109 Z2421 109),Z6198,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z343,Z3741,(R (R Z7450 u16 16) u80 80),Z343⟩,⟨(R Z1199 u88 88),Z4654,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1969,(R Z5392 u103 103),Z1969,Z1969⟩,⟨Z2574,(R (R Z6733 u16 16) u80 80),Z2574,Z2574⟩⟩,⟨⟨Z547,Z4084,(R Z7696 u64 64),Z547⟩,⟨(R u60 Z1429 60),Z5006,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2176,Z5536,Z2176,Z2176⟩,⟨(R u120 Z2872 120),Z6887,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4222 u103 103),(R Z7841 u64 64),(R Z747 u16 16)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5138,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨Z2264,(R Z5726 u103 103),Z2264,Z2264⟩,⟨(R u127 Z3244 127),Z7064,(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3331,Z7120,(R u65 Z24 65)⟩,⟨Z921,(R Z4318 u90 90),Z921,Z921⟩,⟨Z1734,Z5178,Z1734,Z1734⟩,⟨(R u45 Z2302 45),Z5962,(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨(R Z188 u72 72),Z3616,(R (R Z7304 u16 16) u80 80),(R Z188 u72 72)⟩,⟨Z1042,Z4495,Z1042,Z1042⟩,⟨Z1856,Z5316,Z1856,Z1856⟩,⟨(R Z2484 u80 80),(R (R (R Z6345 u16 16) u64 64) u80 80),(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨(R u65 Z440 65),Z3816,(R (R Z7472 u16 16) u80 80),(R u65 Z440 65)⟩,⟨Z1327,(R Z4929 u103 103),Z1327,Z1327⟩,⟨Z2030,Z5444,Z2030,Z2030⟩,⟨(R Z2651 u56 56),(R (R Z6786 u16 16) u80 80),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z580,(R Z4140 u90 90),Z7738,Z580⟩,⟨(R (R u29 Z1483 29) u61 61),Z5062,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨Z2209,(R Z5598 u90 90),Z2209,Z2209⟩,⟨(R u62 (R u60 Z2947 60) 62),(R (R Z6941 u16 16) u80 80),(R u62 (R u60 Z2947 60) 62),(R u62 (R u60 Z2947 60) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3422,Z7149,(R u1 Z42 1)⟩,⟨Z968,Z4346,Z968,Z968⟩,⟨Z1763,(R Z5214 u103 103),Z1763,Z1763⟩,⟨(R u45 Z2330 45),Z6058,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u8 Z249 8),Z3660,(R (R Z7408 u16 16) u80 80),(R u8 Z249 8)⟩,⟨Z1114,Z4555,Z1114,Z1114⟩,⟨(R u45 Z1885 45),(R Z5341 u90 90),(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R u113 Z2513 113),Z6514,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z486,Z3864,Z7490,Z486⟩,⟨Z1393,Z4957,Z1393,Z1393⟩,⟨(R u45 Z2084 45),Z5468,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u62 Z2751 62),(R Z6817 u64 64),(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨Z611,Z4163,Z7770,Z611⟩,⟨(R u29 Z1505 29),Z5088,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2232,(R (R Z5626 u90 90) u103 103),Z2232,Z2232⟩,⟨(R u127 Z3037 127),Z6986,(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3464,(R (R Z7195 u16 16) u80 80),(R u1 Z90 1)⟩,⟨(R u24 Z994 24),(R Z4390 u103 103),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1818,(R Z5238 u90 90),Z1818,Z1818⟩,⟨(R Z2381 u126 126),Z6130,(R Z2381 u126 126),(R Z2381 u126 126)⟩⟩,⟨⟨(R Z295 u72 72),Z3716,(R (R Z7438 u16 16) u80 80),(R Z295 u72 72)⟩,⟨(R u24 Z1155 24),Z4600,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1949,Z5367,Z1949,Z1949⟩,⟨(R u49 Z2531 49),Z6630,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z519,Z4055,Z7612,Z519⟩,⟨Z1416,(R (R Z4983 u90 90) u103 103),Z1416,Z1416⟩,⟨Z2158,(R Z5515 u90 90),Z2158,Z2158⟩,⟨(R (R Z2812 u56 56) u63 63),(R Z6855 u64 64),(R (R Z2812 u56 56) u63 63),(R (R Z2812 u56 56) u63 63)⟩⟩,⟨⟨(R Z695 u16 16),(R Z4201 u90 90),Z7805,(R Z695 u16 16)⟩,⟨(R u29 Z1567 29),Z5109,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u60 Z2250 60),(R Z5682 u103 103),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R (R u60 Z3074 60) u64 64),Z7017,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3563,Z7254,(R u65 Z128 65)⟩,⟨Z1017,(R (R Z4439 u90 90) u103 103),Z1017,Z1017⟩,⟨Z1834,Z5263,Z1834,Z1834⟩,⟨Z2446,Z6238,Z2446,Z2446⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3760,(R (R Z7454 u16 16) u80 80),(R (R Z350 u72 72) u103 103)⟩,⟨(R u24 (R u8 Z1207 8) 24),Z4676,(R u24 (R u8 Z1207 8) 24),(R u24 (R u8 Z1207 8) 24)⟩,⟨Z1973,Z5419,Z1973,Z1973⟩,⟨(R u49 Z2586 49),Z6741,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z555,(R Z4092 u103 103),Z7702,Z555⟩,⟨(R u60 Z1433 60),Z5015,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨Z2180,Z5546,Z2180,Z2180⟩,⟨(R u120 Z2880 120),Z6894,(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨(R Z772 u80 80),Z4227,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1655 u80 80),Z5142,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2273,Z5738,Z2273,Z2273⟩,⟨(R u127 (R Z3259 u125 125) 127),(R (R Z7071 u16 16) u80 80),(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3339,Z7128,(R u65 Z28 65)⟩,⟨(R Z930 u90 90),Z4327,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1749,Z5197,Z1749,Z1749⟩,⟨(R u109 Z2313 109),Z5994,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨(R Z192 u72 72),Z3632,(R Z7352 u64 64),(R Z192 u72 72)⟩,⟨(R u93 Z1077 93),Z4518,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1860,Z5321,Z1860,Z1860⟩,⟨(R u49 Z2493 49),Z6362,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R u65 Z452 65),Z3821,(R (R Z7476 u16 16) u80 80),(R u65 Z452 65)⟩,⟨Z1368,Z4938,Z1368,Z1368⟩,⟨Z2035,Z5448,Z2035,Z2035⟩,⟨(R u120 Z2667 120),(R (R Z6791 u16 16) u80 80),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨(R Z588 u16 16),Z4146,Z7745,(R Z588 u16 16)⟩,⟨(R u93 Z1487 93),Z5066,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2213,(R Z5602 u90 90),Z2213,Z2213⟩,⟨(R u60 Z2962 60),Z6948,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3434,Z7154,(R u65 Z62 65)⟩,⟨Z979,Z4352,Z979,Z979⟩,⟨Z1782,(R Z5222 u90 90),Z1782,Z1782⟩,⟨(R u45 Z2334 45),Z6074,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u8 Z262 8),Z3675,(R (R Z7413 u16 16) u80 80),(R u8 Z262 8)⟩,⟨Z1139,Z4563,Z1139,Z1139⟩,⟨(R u109 Z1917 109),(R Z5345 u90 90),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2518 113),Z6538,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z498,Z3874,Z7498,Z498⟩,⟨Z1401,(R Z4966 u90 90),Z1401,Z1401⟩,⟨(R u109 Z2116 109),Z5476,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u120 Z2763 120),Z6832,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R Z617 u80 80),Z4168,Z7777,(R Z617 u80 80)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5092,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨Z2238,(R Z5638 u90 90),Z2238,Z2238⟩,⟨(R u127 Z3044 127),Z6994,(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3491,(R (R Z7200 u16 16) u80 80),(R u1 Z100 1)⟩,⟨Z998,Z4403,Z998,Z998⟩,⟨Z1822,(R Z5242 u90 90),Z1822,Z1822⟩,⟨(R u45 Z2386 45),Z6146,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R Z299 u72 72),Z3722,(R (R Z7442 u16 16) u80 80),(R Z299 u72 72)⟩,⟨Z1187,(R Z4623 u103 103),Z1187,Z1187⟩,⟨Z1957,Z5375,Z1957,Z1957⟩,⟨(R u113 Z2551 113),(R Z6686 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z536,Z4068,(R Z7629 u64 64),Z536⟩,⟨(R u60 Z1420 60),Z4991,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2164,Z5523,Z2164,Z2164⟩,⟨(R u120 Z2820 120),Z6863,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R Z718 u80 80),Z4207,Z7819,(R Z718 u80 80)⟩,⟨(R u127 (R u93 Z1583 93) 127),(R Z5117 u90 90),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨Z2255,(R Z5709 u103 103),Z2255,Z2255⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z7026 u64 64),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3572,Z7266,(R u8 Z146 8)⟩,⟨Z1024,(R Z4444 u90 90),Z1024,Z1024⟩,⟨Z1838,Z5272,Z1838,Z1838⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z6313 u16 16) u80 80),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R u24 (R u8 Z356 8) 24),Z3764,(R (R Z7458 u16 16) u80 80),(R u24 (R u8 Z356 8) 24)⟩,⟨(R u24 (R u8 Z1218 8) 24),(R Z4908 u90 90),(R u24 (R u8 Z1218 8) 24),(R u24 (R u8 Z1218 8) 24)⟩,⟨Z1982,Z5424,Z1982,Z1982⟩,⟨(R u113 Z2602 113),(R (R Z6749 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z560,Z4103,Z7709,Z560⟩,⟨Z1456,Z5024,Z1456,Z1456⟩,⟨Z2185,Z5554,Z2185,Z2185⟩,⟨(R u120 (R Z2890 u88 88) 120),(R (R Z6902 u16 16) u80 80),(R u120 (R Z2890 u88 88) 120),(R u120 (R Z2890 u88 88) 120)⟩⟩,⟨⟨Z830,Z4254,Z830,Z830⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5150,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2281,(R Z5763 u103 103),Z2281,Z2281⟩,⟨(R u127 (R u120 Z3298 120) 127),(R (R Z7075 u16 16) u80 80),(R u127 (R u120 Z3298 120) 127),(R u127 (R u120 Z3298 120) 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3318,(R (R Z7080 u16 16) u80 80),(R u1 Z6 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4270,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5159,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2291 u124 124),(R Z5791 u103 103),(R Z2291 u124 124),(R Z2291 u124 124)⟩⟩,⟨⟨Z175,Z3579,(R (R Z7294 u16 16) u80 80),Z175⟩,⟨Z1035,(R Z4452 u90 90),Z1035,Z1035⟩,⟨Z1848,(R Z5286 u103 103),Z1848,Z1848⟩,⟨Z2469,(R (R Z6326 u16 16) u80 80),Z2469,Z2469⟩⟩,⟨⟨(R u24 (R u8 Z365 8) 24),Z3793,(R (R Z7463 u16 16) u80 80),(R u24 (R u8 Z365 8) 24)⟩,⟨(R u93 Z1293 93),Z4916,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1996,(R Z5433 u90 90),Z1996,Z1996⟩,⟨(R u113 Z2613 113),(R Z6778 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z567,Z4130,Z7716,Z567⟩,⟨(R Z1464 u124 124),Z5037,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨Z2191,Z5572,Z2191,Z2191⟩,⟨(R u113 Z2921 113),(R (R Z6933 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3359,Z7137,(R u65 Z34 65)⟩,⟨Z936,Z4333,Z936,Z936⟩,⟨Z1756,Z5203,Z1756,Z1756⟩,⟨(R u109 Z2319 109),Z6030,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3642,(R (R Z7400 u16 16) u80 80),(R u65 Z221 65)⟩,⟨Z1095,(R Z4524 u103 103),Z1095,Z1095⟩,⟨Z1866,Z5330,Z1866,Z1866⟩,⟨(R u113 Z2506 113),Z6390,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z470,Z3854,(R (R (R Z7482 u16 16) u64 64) u80 80),Z470⟩,⟨Z1382,Z4945,Z1382,Z1382⟩,⟨(R u8 Z2048 8),Z5457,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R u113 Z2713 113),Z6800,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z595,Z4152,Z7751,Z595⟩,⟨(R u93 Z1496 93),(R Z5075 u90 90),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2220,(R Z5611 u90 90),Z2220,Z2220⟩,⟨(R (R Z2996 u90 90) u124 124),Z6962,(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3454,(R (R Z7173 u16 16) u80 80),(R u65 Z67 65)⟩,⟨Z986,Z4378,Z986,Z986⟩,⟨Z1799,(R Z5227 u103 103),Z1799,Z1799⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6094,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩⟩,⟨⟨Z282,Z3684,(R (R Z7420 u16 16) u80 80),Z282⟩,⟨(R Z1145 u88 88),Z4572,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1934,(R Z5355 u103 103),Z1934,Z1934⟩,⟨(R u49 Z2524 49),Z6570,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z508 u90 90),Z3879,Z7532,(R Z508 u90 90)⟩,⟨Z1408,(R Z4971 u103 103),Z1408,Z1408⟩,⟨Z2136,Z5494,Z2136,Z2136⟩,⟨(R Z2785 u126 126),Z6840,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4192,(R Z7795 u64 64),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R Z1552 u90 90) u126 126),Z5097,(R (R Z1552 u90 90) u126 126),(R (R Z1552 u90 90) u126 126)⟩,⟨Z2243,Z5667,Z2243,Z2243⟩,⟨(R u60 Z3060 60),Z7002,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3500,Z7241,(R u65 Z115 65)⟩,⟨Z1003,(R Z4427 u90 90),Z1003,Z1003⟩,⟨Z1827,Z5252,Z1827,Z1827⟩,⟨(R u127 (R u109 Z2411 109) 127),(R (R Z6173 u16 16) u80 80),(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩⟩,⟨⟨(R u8 Z310 8),Z3737,(R (R Z7447 u16 16) u80 80),(R u8 Z310 8)⟩,⟨(R Z1196 u88 88),(R Z4631 u103 103),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1965,Z5385,Z1965,Z1965⟩,⟨(R u113 Z2556 113),Z6724,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z544,Z4079,Z7691,Z544⟩,⟨(R u60 Z1426 60),Z5003,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2173,Z5533,Z2173,Z2173⟩,⟨(R u120 Z2868 120),Z6871,(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z724,Z4216,Z7830,Z724⟩,⟨(R u127 (R u93 Z1594 93) 127),(R Z5122 u90 90),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨Z2260,Z5719,Z2260,Z2260⟩,⟨(R u62 (R Z3183 u61 61) 62),Z7059,(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3325,Z7100,(R u65 Z21 65)⟩,⟨Z905,Z4296,Z905,Z905⟩,⟨Z1723,(R Z5167 u103 103),Z1723,Z1723⟩,⟨(R u45 Z2297 45),(R Z5823 u103 103),(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z182,Z3613,(R (R Z7299 u16 16) u80 80),Z182⟩,⟨Z1039,Z4486,Z1039,Z1039⟩,⟨Z1853,Z5313,Z1853,Z1853⟩,⟨Z2478,(R (R Z6338 u16 16) u80 80),Z2478,Z2478⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z3800,(R (R (R Z7467 u16 16) u64 64) u80 80),(R (R u8 Z375 8) u16 16)⟩,⟨Z1321,Z4926,Z1321,Z1321⟩,⟨Z2001,(R Z5437 u90 90),Z2001,Z2001⟩,⟨(R u113 Z2617 113),(R (R Z6783 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z574,Z4136,Z7733,Z574⟩,⟨(R u29 Z1471 29),Z5059,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2203,(R Z5591 u90 90),Z2203,Z2203⟩,⟨(R u113 Z2934 113),(R (R Z6938 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3395,(R Z7144 u64 64),(R u1 Z39 1)⟩,⟨Z960,(R Z4339 u103 103),Z960,Z960⟩,⟨Z1760,Z5211,Z1760,Z1760⟩,⟨(R u109 Z2326 109),(R (R Z6042 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3652,(R (R Z7404 u16 16) u80 80),(R u65 Z233 65)⟩,⟨(R u24 Z1107 24),Z4532,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1870,Z5334,Z1870,Z1870⟩,⟨(R u113 Z2510 113),Z6426,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z476,Z3860,(R (R Z7486 u16 16) u80 80),Z476⟩,⟨Z1388,Z4954,Z1388,Z1388⟩,⟨(R u120 Z2073 120),(R Z5465 u103 103),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨Z2734,Z6811,Z2734,Z2734⟩⟩,⟨⟨Z605,(R Z4159 u103 103),(R Z7758 u64 64),Z605⟩,⟨(R u29 Z1502 29),(R Z5080 u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2225,(R Z5619 u90 90),Z2225,Z2225⟩,⟨(R u60 Z3007 60),Z6983,(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3460,(R (R Z7192 u16 16) u80 80),(R u65 Z71 65)⟩,⟨Z991,Z4386,Z991,Z991⟩,⟨(R Z1814 u103 103),(R Z5235 u90 90),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u109 Z2360 109),(R (R Z6110 u16 16) u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z292,Z3710,(R (R Z7435 u16 16) u80 80),Z292⟩,⟨(R u24 Z1151 24),Z4595,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z1943,Z5364,Z1943,Z1943⟩,⟨(R u49 Z2528 49),Z6586,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z512,Z4051,(R Z7565 u64 64),Z512⟩,⟨Z1412,(R Z4980 u90 90),Z1412,Z1412⟩,⟨Z2152,(R Z5512 u90 90),Z2152,Z2152⟩,⟨(R (R Z2809 u56 56) u63 63),Z6848,(R (R Z2809 u56 56) u63 63),(R (R Z2809 u56 56) u63 63)⟩⟩,⟨⟨(R Z692 u16 16),Z4198,Z7800,(R Z692 u16 16)⟩,⟨(R u29 Z1556 29),Z5105,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2247,Z5675,Z2247,Z2247⟩,⟨(R u60 Z3067 60),Z7011,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3506,Z7248,(R u65 Z125 65)⟩,⟨(R u24 Z1007 24),(R Z4434 u90 90),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1831,(R Z5260 u103 103),Z1831,Z1831⟩,⟨(R u127 (R u109 Z2424 109) 127),Z6202,(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩⟩,⟨⟨(R Z347 u72 72),Z3756,(R (R Z7451 u16 16) u80 80),(R Z347 u72 72)⟩,⟨(R u24 Z1202 24),Z4655,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z1970,Z5398,Z1970,Z1970⟩,⟨(R u49 Z2576 49),Z6735,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z548,Z4087,Z7697,Z548⟩,⟨Z1430,Z5007,Z1430,Z1430⟩,⟨Z2177,Z5537,Z2177,Z2177⟩,⟨(R u120 Z2874 120),Z6890,(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4223 u103 103),(R Z7842 u64 64),(R Z748 u16 16)⟩,⟨Z1645,Z5139,Z1645,Z1645⟩,⟨Z2269,(R Z5727 u103 103),Z2269,Z2269⟩,⟨(R u127 Z3246 127),Z7065,(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3333,Z7121,(R u65 Z25 65)⟩,⟨Z922,(R Z4319 u90 90),Z922,Z922⟩,⟨Z1735,Z5193,Z1735,Z1735⟩,⟨(R u45 Z2303 45),(R (R Z5970 u16 16) u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨(R Z189 u72 72),Z3618,(R (R Z7305 u16 16) u80 80),(R Z189 u72 72)⟩,⟨(R u29 Z1044 29),Z4496,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1857,Z5317,Z1857,Z1857⟩,⟨(R Z2485 u80 80),(R (R (R Z6346 u16 16) u64 64) u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R u65 Z441 65),Z3817,(R (R (R Z7473 u16 16) u64 64) u80 80),(R u65 Z441 65)⟩,⟨Z1329,Z4930,Z1329,Z1329⟩,⟨Z2031,Z5445,Z2031,Z2031⟩,⟨(R u120 Z2660 120),(R (R Z6787 u16 16) u80 80),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z581,Z4142,(R Z7740 u64 64),Z581⟩,⟨(R u93 Z1484 93),Z5063,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2210,(R Z5599 u90 90),Z2210,Z2210⟩,⟨(R u62 Z2952 62),(R (R Z6943 u16 16) u80 80),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3427,(R Z7151 u64 64),(R u1 Z43 1)⟩,⟨Z969,Z4347,Z969,Z969⟩,⟨Z1765,Z5215,Z1765,Z1765⟩,⟨(R u45 Z2331 45),Z6062,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z256,Z3671,(R (R Z7409 u16 16) u80 80),Z256⟩,⟨Z1128,Z4556,Z1128,Z1128⟩,⟨(R u45 Z1886 45),(R Z5342 u90 90),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u113 Z2514 113),Z6521,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z489,Z3866,Z7494,Z489⟩,⟨Z1394,(R Z4958 u103 103),Z1394,Z1394⟩,⟨(R u45 Z2095 45),(R Z5473 u103 103),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u62 Z2752 62),Z6829,(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨(R Z613 u80 80),Z4164,Z7773,(R Z613 u80 80)⟩,⟨(R u29 Z1506 29),(R Z5089 u90 90),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2235,(R (R Z5627 u90 90) u103 103),Z2235,Z2235⟩,⟨(R u127 Z3038 127),Z6987,(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3467,(R (R Z7196 u16 16) u80 80),(R u1 Z91 1)⟩,⟨(R u24 Z995 24),(R Z4391 u103 103),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1819,(R (R Z5239 u90 90) u103 103),Z1819,Z1819⟩,⟨Z2382,Z6134,Z2382,Z2382⟩⟩,⟨⟨(R Z296 u72 72),Z3718,(R (R Z7439 u16 16) u80 80),(R Z296 u72 72)⟩,⟨(R u24 Z1158 24),Z4602,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1951,Z5368,Z1951,Z1951⟩,⟨(R u49 Z2532 49),Z6654,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z522,Z4058,Z7613,Z522⟩,⟨(R u60 Z1417 60),(R Z4984 u90 90),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2159,(R Z5516 u90 90),Z2159,Z2159⟩,⟨(R u127 (R u120 Z2815 120) 127),Z6856,(R u127 (R u120 Z2815 120) 127),(R u127 (R u120 Z2815 120) 127)⟩⟩,⟨⟨Z696,(R Z4202 u90 90),Z7806,Z696⟩,⟨(R u93 Z1580 93),Z5110,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2251,Z5688,Z2251,Z2251⟩,⟨(R (R u60 Z3075 60) u64 64),Z7018,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3564,Z7257,(R u65 Z129 65)⟩,⟨Z1018,(R (R Z4440 u90 90) u103 103),Z1018,Z1018⟩,⟨Z1835,(R Z5269 u103 103),Z1835,Z1835⟩,⟨(R Z2456 u64 64),(R (R Z6294 u16 16) u80 80),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3761,(R (R Z7455 u16 16) u80 80),(R (R Z351 u72 72) u103 103)⟩,⟨(R u24 (R u8 Z1209 8) 24),Z4905,(R u24 (R u8 Z1209 8) 24),(R u24 (R u8 Z1209 8) 24)⟩,⟨Z1974,Z5420,Z1974,Z1974⟩,⟨(R u49 Z2587 49),Z6742,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z556,Z4094,(R Z7704 u64 64),Z556⟩,⟨Z1444,Z5016,Z1444,Z1444⟩,⟨Z2182,(R Z5551 u103 103),Z2182,Z2182⟩,⟨(R u120 Z2883 120),Z6895,(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨(R Z773 u80 80),Z4231,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R Z1656 u80 80) u88 88),Z5143,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨Z2275,(R Z5753 u103 103),Z2275,Z2275⟩,⟨(R u127 (R Z3260 u125 125) 127),(R (R Z7072 u16 16) u80 80),(R u127 (R Z3260 u125 125) 127),(R u127 (R Z3260 u125 125) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3341,Z7129,(R u65 Z29 65)⟩,⟨(R Z931 u90 90),Z4328,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1751,Z5198,Z1751,Z1751⟩,⟨(R u109 Z2314 109),Z5998,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R Z193 u72 72),Z3633,Z7380,(R Z193 u72 72)⟩,⟨(R u93 Z1082 93),Z4519,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1862,Z5322,Z1862,Z1862⟩,⟨(R u49 Z2495 49),Z6366,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z455,Z3823,(R (R Z7477 u16 16) u80 80),Z455⟩,⟨Z1374,(R Z4939 u90 90),Z1374,Z1374⟩,⟨(R u8 Z2037 8),Z5449,(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨(R u120 Z2673 120),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨(R Z590 u16 16),Z4147,(R Z7747 u64 64),(R Z590 u16 16)⟩,⟨(R u93 Z1489 93),Z5067,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2214,(R Z5603 u90 90),Z2214,Z2214⟩,⟨(R u62 Z2965 62),Z6952,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3437,(R Z7157 u64 64),(R u65 Z63 65)⟩,⟨Z980,(R Z4369 u90 90),Z980,Z980⟩,⟨Z1783,Z5223,Z1783,Z1783⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6078,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩⟩,⟨⟨(R u8 Z263 8),Z3677,(R (R Z7414 u16 16) u80 80),(R u8 Z263 8)⟩,⟨Z1140,Z4564,Z1140,Z1140⟩,⟨(R Z1920 u103 103),(R Z5346 u90 90),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2519 113),Z6542,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z500,Z3875,(R Z7500 u64 64),Z500⟩,⟨Z1402,Z4967,Z1402,Z1402⟩,⟨(R u109 Z2121 109),(R Z5481 u103 103),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u120 Z2764 120),Z6833,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z618,Z4170,Z7779,Z618⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5093,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨Z2239,Z5653,Z2239,Z2239⟩,⟨(R Z3049 u124 124),Z6995,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3493,(R (R (R Z7201 u16 16) u64 64) u80 80),(R u1 Z101 1)⟩,⟨Z999,(R Z4422 u90 90),Z999,Z999⟩,⟨Z1823,Z5247,Z1823,Z1823⟩,⟨(R u45 Z2393 45),Z6150,(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨Z300,Z3724,(R (R (R Z7443 u16 16) u64 64) u80 80),Z300⟩,⟨Z1190,(R Z4624 u103 103),Z1190,Z1190⟩,⟨Z1960,Z5376,Z1960,Z1960⟩,⟨(R u113 Z2552 113),Z6713,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z539,(R Z4070 u90 90),(R Z7631 u64 64),Z539⟩,⟨Z1421,Z4992,Z1421,Z1421⟩,⟨Z2165,(R Z5524 u103 103),Z2165,Z2165⟩,⟨(R u127 (R u120 Z2822 120) 127),Z6864,(R u127 (R u120 Z2822 120) 127),(R u127 (R u120 Z2822 120) 127)⟩⟩,⟨⟨(R Z719 u80 80),Z4208,Z7820,(R Z719 u80 80)⟩,⟨(R u93 Z1590 93),(R Z5118 u90 90),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u60 Z2256 60),Z5710,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),(R Z7030 u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3574,Z7275,(R u8 Z158 8)⟩,⟨Z1025,(R Z4446 u90 90),Z1025,Z1025⟩,⟨Z1840,(R Z5277 u103 103),Z1840,Z1840⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z6314 u16 16) u80 80),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨(R u8 Z357 8),Z3765,(R (R Z7459 u16 16) u80 80),(R u8 Z357 8)⟩,⟨(R (R u24 Z1223 24) u56 56),Z4910,(R (R u24 Z1223 24) u56 56),(R (R u24 Z1223 24) u56 56)⟩,⟨Z1983,Z5425,Z1983,Z1983⟩,⟨(R u113 Z2603 113),Z6750,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z561,Z4104,Z7710,Z561⟩,⟨(R Z1460 u90 90),(R Z5029 u103 103),(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨Z2186,(R Z5559 u103 103),Z2186,Z2186⟩,⟨(R u120 (R Z2891 u88 88) 120),(R Z6916 u64 64),(R u120 (R Z2891 u88 88) 120),(R u120 (R Z2891 u88 88) 120)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4256,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5151,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2283,Z5769,Z2283,Z2283⟩,⟨(R u127 (R u120 Z3299 120) 127),(R (R Z7076 u16 16) u80 80),(R u127 (R u120 Z3299 120) 127),(R u127 (R u120 Z3299 120) 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3319,(R (R (R Z7081 u16 16) u64 64) u80 80),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4272,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5160,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2292 u124 124),Z5797,(R Z2292 u124 124),(R Z2292 u124 124)⟩⟩,⟨⟨Z176,Z3589,(R (R Z7296 u16 16) u80 80),Z176⟩,⟨(R Z1036 u88 88),Z4472,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1849,(R Z5287 u103 103),Z1849,Z1849⟩,⟨Z2472,(R (R Z6330 u16 16) u80 80),Z2472,Z2472⟩⟩,⟨⟨(R u8 Z366 8),Z3794,(R (R Z7464 u16 16) u80 80),(R u8 Z366 8)⟩,⟨(R u93 Z1299 93),Z4922,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1998,(R Z5434 u90 90),Z1998,Z1998⟩,⟨(R u113 Z2614 113),(R (R Z6779 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z568,Z4132,Z7720,Z568⟩,⟨(R (R Z1465 u90 90) u124 124),Z5042,(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨Z2197,(R Z5587 u90 90),Z2197,Z2197⟩,⟨(R u113 Z2927 113),(R (R Z6935 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨Z35,Z3366,Z7138,Z35⟩,⟨Z941,Z4334,Z941,Z941⟩,⟨Z1757,Z5208,Z1757,Z1757⟩,⟨(R u109 Z2321 109),Z6034,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3644,(R (R Z7401 u16 16) u80 80),(R u65 Z226 65)⟩,⟨(R u24 Z1096 24),Z4527,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1867,Z5331,Z1867,Z1867⟩,⟨(R u113 Z2507 113),Z6410,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z471,Z3855,(R (R Z7483 u16 16) u80 80),Z471⟩,⟨Z1383,Z4947,Z1383,Z1383⟩,⟨Z2067,Z5458,Z2067,Z2067⟩,⟨(R u113 Z2714 113),Z6803,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z599,Z4154,Z7752,Z599⟩,⟨(R (R u93 Z1499 93) u125 125),Z5077,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2222,(R Z5612 u90 90),Z2222,Z2222⟩,⟨(R (R Z2997 u90 90) u126 126),Z6964,(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3455,(R Z7187 u64 64),(R u65 Z68 65)⟩,⟨Z988,Z4379,Z988,Z988⟩,⟨Z1800,Z5228,Z1800,Z1800⟩,⟨(R u109 Z2356 109),(R Z6098 u64 64),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z283,Z3688,(R (R Z7421 u16 16) u80 80),Z283⟩,⟨(R Z1147 u88 88),(R Z4591 u103 103),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1936,Z5357,Z1936,Z1936⟩,⟨(R u49 Z2525 49),Z6574,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z509 u90 90),Z3881,Z7546,(R Z509 u90 90)⟩,⟨Z1409,Z4973,Z1409,Z1409⟩,⟨Z2145,(R Z5509 u90 90),Z2145,Z2145⟩,⟨Z2787,Z6841,Z2787,Z2787⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4194,Z7797,(R u109 (R u93 Z663 93) 109)⟩,⟨Z1553,(R Z5102 u90 90),Z1553,Z1553⟩,⟨Z2244,(R Z5672 u103 103),Z2244,Z2244⟩,⟨(R u60 Z3061 60),Z7006,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3501,Z7242,(R u65 Z116 65)⟩,⟨Z1004,(R Z4428 u90 90),Z1004,Z1004⟩,⟨Z1828,Z5253,Z1828,Z1828⟩,⟨(R u109 Z2412 109),Z6178,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z320,Z3738,(R (R Z7448 u16 16) u80 80),Z320⟩,⟨(R Z1197 u88 88),Z4650,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1966,(R Z5390 u103 103),Z1966,Z1966⟩,⟨(R u113 Z2557 113),Z6725,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z545,Z4080,Z7694,Z545⟩,⟨Z1427,(R Z5004 u103 103),Z1427,Z1427⟩,⟨Z2174,(R Z5534 u103 103),Z2174,Z2174⟩,⟨(R u120 Z2869 120),(R Z6873 u64 64),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R Z745 u16 16),Z4219,(R Z7831 u64 64),(R Z745 u16 16)⟩,⟨(R u127 (R u93 Z1595 93) 127),(R Z5130 u103 103),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u60 Z2261 60),Z5720,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R u127 Z3242 127),Z7060,(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3327,(R Z7106 u64 64),(R u65 Z22 65)⟩,⟨Z906,Z4314,Z906,Z906⟩,⟨Z1725,Z5172,Z1725,Z1725⟩,⟨(R u45 Z2298 45),Z5838,(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨Z183,Z3614,(R (R Z7300 u16 16) u80 80),Z183⟩,⟨(R Z1040 u88 88),Z4487,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1854,(R Z5314 u90 90),Z1854,Z1854⟩,⟨Z2482,(R (R Z6341 u16 16) u80 80),Z2482,Z2482⟩⟩,⟨⟨(R u1 Z408 1),Z3811,(R (R Z7468 u16 16) u80 80),(R u1 Z408 1)⟩,⟨Z1322,Z4927,Z1322,Z1322⟩,⟨Z2002,(R Z5438 u90 90),Z2002,Z2002⟩,⟨Z2628,(R (R Z6784 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z575,(R Z4138 u90 90),Z7734,Z575⟩,⟨(R u29 Z1473 29),(R Z5060 u90 90),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2204,(R Z5592 u90 90),Z2204,Z2204⟩,⟨(R Z2942 u125 125),(R (R Z6939 u16 16) u80 80),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3413,Z7145,(R u1 Z40 1)⟩,⟨Z962,(R Z4340 u103 103),Z962,Z962⟩,⟨Z1761,Z5212,Z1761,Z1761⟩,⟨(R (R u109 Z2328 109) u125 125),Z6046,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨Z244,Z3653,(R (R Z7405 u16 16) u80 80),Z244⟩,⟨(R u24 Z1108 24),Z4535,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1871,Z5335,Z1871,Z1871⟩,⟨(R u113 Z2511 113),Z6430,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z478,Z3861,(R (R (R Z7487 u16 16) u64 64) u80 80),Z478⟩,⟨Z1390,Z4955,Z1390,Z1390⟩,⟨(R (R Z2078 u72 72) u103 103),Z5466,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u62 Z2742 62),Z6812,(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨Z606,(R Z4160 u103 103),(R Z7767 u64 64),Z606⟩,⟨(R u29 Z1503 29),Z5081,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2229,(R Z5620 u90 90),Z2229,Z2229⟩,⟨(R u60 Z3009 60),Z6984,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩⟩,⟨⟨⟨Z88,Z3462,(R (R Z7193 u16 16) u80 80),Z88⟩,⟨Z992,Z4387,Z992,Z992⟩,⟨Z1815,(R Z5236 u90 90),Z1815,Z1815⟩,⟨(R u109 Z2362 109),Z6114,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z293,Z3712,(R (R Z7436 u16 16) u80 80),Z293⟩,⟨(R u24 Z1152 24),Z4596,(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z1946,(R Z5365 u103 103),Z1946,Z1946⟩,⟨(R u49 Z2529 49),Z6589,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z516,Z4052,Z7582,Z516⟩,⟨Z1413,(R Z4981 u90 90),Z1413,Z1413⟩,⟨Z2156,(R (R Z5513 u90 90) u103 103),Z2156,Z2156⟩,⟨(R Z2810 u56 56),Z6849,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R Z693 u16 16),Z4199,Z7801,(R Z693 u16 16)⟩,⟨(R u29 Z1564 29),Z5106,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u60 Z2248 60),(R Z5680 u103 103),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u60 Z3068 60),(R Z7015 u64 64),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3547,Z7249,(R u65 Z126 65)⟩,⟨(R u24 Z1008 24),(R Z4435 u90 90),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1832,Z5261,Z1832,Z1832⟩,⟨Z2435,Z6206,Z2435,Z2435⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3758,(R (R (R Z7452 u16 16) u64 64) u80 80),(R (R Z348 u72 72) u103 103)⟩,⟨(R u24 (R u8 Z1204 8) 24),Z4656,(R u24 (R u8 Z1204 8) 24),(R u24 (R u8 Z1204 8) 24)⟩,⟨Z1971,Z5403,Z1971,Z1971⟩,⟨(R u49 Z2578 49),Z6738,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z550,Z4088,Z7698,Z550⟩,⟨(R u60 Z1431 60),(R Z5013 u103 103),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2178,Z5542,Z2178,Z2178⟩,⟨(R u120 Z2877 120),Z6891,(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨Z750,(R Z4224 u103 103),(R Z7852 u64 64),Z750⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5140 u103 103),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨Z2270,Z5732,Z2270,Z2270⟩,⟨(R u127 Z3254 127),(R (R Z7068 u16 16) u80 80),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3335,Z7125,(R u65 Z26 65)⟩,⟨Z925,Z4322,Z925,Z925⟩,⟨Z1736,Z5194,Z1736,Z1736⟩,⟨(R u45 Z2306 45),Z5974,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨(R Z190 u72 72),Z3619,Z7328,(R Z190 u72 72)⟩,⟨(R u93 Z1070 93),Z4515,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1858,Z5318,Z1858,Z1858⟩,⟨(R Z2486 u80 80),Z6350,(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨(R u65 Z446 65),Z3818,(R (R Z7474 u16 16) u80 80),(R u65 Z446 65)⟩,⟨Z1330,Z4931,Z1330,Z1330⟩,⟨Z2032,(R Z5446 u103 103),Z2032,Z2032⟩,⟨(R u120 Z2661 120),(R (R Z6788 u16 16) u80 80),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z585,Z4143,Z7741,Z585⟩,⟨(R u93 Z1485 93),Z5064,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2211,(R (R Z5600 u90 90) u103 103),Z2211,Z2211⟩,⟨(R u62 (R u60 Z2958 60) 62),(R (R Z6944 u16 16) u80 80),(R u62 (R u60 Z2958 60) 62),(R u62 (R u60 Z2958 60) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3432,Z7152,(R u1 Z44 1)⟩,⟨Z970,Z4350,Z970,Z970⟩,⟨Z1770,Z5216,Z1770,Z1770⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6066,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩⟩,⟨⟨(R u8 Z258 8),Z3672,(R (R (R Z7410 u16 16) u64 64) u80 80),(R u8 Z258 8)⟩,⟨Z1131,(R Z4559 u103 103),Z1131,Z1131⟩,⟨(R u109 Z1905 109),(R Z5343 u90 90),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2515 113),Z6522,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z492,Z3868,Z7495,Z492⟩,⟨Z1395,Z4960,Z1395,Z1395⟩,⟨(R u109 Z2110 109),Z5474,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u62 Z2754 62),Z6830,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R Z614 u80 80),Z4166,(R Z7775 u64 64),(R Z614 u80 80)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5090,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨Z2236,(R Z5632 u90 90),Z2236,Z2236⟩,⟨(R u127 Z3042 127),Z6989,(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3488,(R (R Z7197 u16 16) u80 80),(R u1 Z92 1)⟩,⟨(R u24 Z996 24),(R Z4392 u103 103),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1820,(R Z5240 u90 90),Z1820,Z1820⟩,⟨(R u45 Z2383 45),Z6138,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R Z297 u72 72),Z3719,(R (R Z7440 u16 16) u80 80),(R Z297 u72 72)⟩,⟨Z1167,Z4603,Z1167,Z1167⟩,⟨Z1953,Z5373,Z1953,Z1953⟩,⟨(R u113 Z2549 113),Z6674,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z528,Z4062,Z7614,Z528⟩,⟨Z1418,(R Z4985 u90 90),Z1418,Z1418⟩,⟨Z2160,Z5521,Z2160,Z2160⟩,⟨(R u120 Z2817 120),Z6857,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z714,(R Z4203 u90 90),(R Z7816 u64 64),Z714⟩,⟨(R u93 Z1581 93),(R Z5115 u90 90),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u60 Z2252 60),Z5693,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R u60 Z3076 60),Z7019,(R u60 Z3076 60),(R u60 Z3076 60)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3566,Z7258,(R u65 Z130 65)⟩,⟨Z1019,(R Z4442 u90 90),Z1019,Z1019⟩,⟨Z1836,Z5270,Z1836,Z1836⟩,⟨(R Z2457 u16 16),(R (R Z6309 u16 16) u80 80),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R Z352 u103 103),Z3762,(R (R Z7456 u16 16) u80 80),(R Z352 u103 103)⟩,⟨(R u24 (R u8 Z1213 8) 24),Z4906,(R u24 (R u8 Z1213 8) 24),(R u24 (R u8 Z1213 8) 24)⟩,⟨Z1975,Z5422,Z1975,Z1975⟩,⟨(R u49 Z2588 49),Z6744,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z557,Z4095,Z7705,Z557⟩,⟨Z1445,(R Z5021 u103 103),Z1445,Z1445⟩,⟨Z2183,Z5552,Z2183,Z2183⟩,⟨(R u120 (R Z2888 u88 88) 120),Z6896,(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨(R Z774 u80 80),Z4235,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R (R Z1657 u80 80) u88 88),Z5148,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨Z2277,Z5754,Z2277,Z2277⟩,⟨(R u127 (R Z3261 u125 125) 127),(R (R Z7073 u16 16) u80 80),(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3351,Z7130,(R u65 Z30 65)⟩,⟨Z932,Z4330,Z932,Z932⟩,⟨Z1752,(R Z5200 u103 103),Z1752,Z1752⟩,⟨(R u109 Z2315 109),Z6002,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z194,Z3637,(R Z7382 u64 64),Z194⟩,⟨(R u93 Z1083 93),Z4520,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1863,(R Z5327 u90 90),Z1863,Z1863⟩,⟨(R u49 Z2497 49),Z6374,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z459,Z3824,(R (R (R Z7478 u16 16) u64 64) u80 80),Z459⟩,⟨Z1377,Z4940,Z1377,Z1377⟩,⟨(R u8 Z2039 8),Z5454,(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨(R Z2678 u124 124),Z6793,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R Z591 u16 16),Z4148,Z7748,(R Z591 u16 16)⟩,⟨(R u93 Z1490 93),Z5068,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2215,(R Z5608 u90 90),Z2215,Z2215⟩,⟨(R (R Z2993 u124 124) u126 126),Z6954,(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3439,(R Z7162 u64 64),(R u65 Z64 65)⟩,⟨Z983,(R Z4370 u90 90),Z983,Z983⟩,⟨Z1788,Z5224,Z1788,Z1788⟩,⟨(R u45 Z2336 45),Z6082,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z265,Z3680,(R (R Z7415 u16 16) u80 80),Z265⟩,⟨(R Z1142 u88 88),Z4567,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1924,(R Z5347 u90 90),Z1924,Z1924⟩,⟨(R u113 Z2521 113),Z6546,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z503,Z3876,Z7516,Z503⟩,⟨Z1404,Z4968,Z1404,Z1404⟩,⟨(R u109 Z2122 109),(R Z5482 u103 103),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u120 Z2772 120),Z6836,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4171,(R Z7781 u64 64),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1528 93),(R Z5094 u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2240,Z5654,Z2240,Z2240⟩,⟨(R u60 Z3054 60),Z6996,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3495,Z7206,(R u1 Z102 1)⟩,⟨(R u24 Z1000 24),(R Z4423 u90 90),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1824,Z5249,Z1824,Z1824⟩,⟨(R u45 Z2395 45),Z6154,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u8 Z303 8),Z3726,(R (R Z7444 u16 16) u80 80),(R u8 Z303 8)⟩,⟨Z1192,(R Z4626 u103 103),Z1192,Z1192⟩,⟨Z1961,Z5377,Z1961,Z1961⟩,⟨(R u113 Z2553 113),(R (R Z6716 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z541,(R Z4071 u90 90),Z7688,Z541⟩,⟨(R u60 Z1422 60),Z4993,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2166,Z5526,Z2166,Z2166⟩,⟨(R u127 Z2828 127),Z6865,(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨(R Z720 u80 80),Z4211,(R Z7822 u64 64),(R Z720 u80 80)⟩,⟨(R u93 Z1591 93),(R (R Z5119 u90 90) u103 103),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2257,Z5711,Z2257,Z2257⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R Z7038 u16 16) u80 80),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3575,Z7276,(R u8 Z159 8)⟩,⟨Z1029,(R Z4447 u90 90),Z1029,Z1029⟩,⟨Z1845,Z5279,Z1845,Z1845⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R Z6318 u16 16) u80 80),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨(R u24 (R u8 Z359 8) 24),Z3767,(R (R (R Z7460 u16 16) u64 64) u80 80),(R u24 (R u8 Z359 8) 24)⟩,⟨Z1254,Z4911,Z1254,Z1254⟩,⟨Z1984,Z5426,Z1984,Z1984⟩,⟨(R u113 Z2604 113),Z6751,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z562,Z4122,(R Z7711 u64 64),Z562⟩,⟨(R (R Z1461 u90 90) u124 124),(R Z5030 u103 103),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨Z2187,(R Z5560 u103 103),Z2187,Z2187⟩,⟨(R u120 (R Z2892 u88 88) 120),(R (R Z6917 u16 16) u80 80),(R u120 (R Z2892 u88 88) 120),(R u120 (R Z2892 u88 88) 120)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4260,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5152,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2286,Z5774,Z2286,Z2286⟩,⟨(R u127 Z3300 127),(R (R Z7077 u16 16) u80 80),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3320,Z7098,(R u65 Z19 65)⟩,⟨Z883,Z4273,Z883,Z883⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5165 u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2293 u124 124),Z5802,(R Z2293 u124 124),(R Z2293 u124 124)⟩⟩,⟨⟨Z177,Z3591,(R (R Z7297 u16 16) u80 80),Z177⟩,⟨(R Z1037 u88 88),(R Z4483 u103 103),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1850,Z5293,Z1850,Z1850⟩,⟨Z2473,(R (R Z6334 u16 16) u80 80),Z2473,Z2473⟩⟩,⟨⟨(R u24 (R u8 Z369 8) 24),Z3797,(R (R Z7465 u16 16) u80 80),(R u24 (R u8 Z369 8) 24)⟩,⟨(R Z1304 u90 90),Z4923,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z1999,(R (R Z5435 u90 90) u103 103),Z1999,Z1999⟩,⟨(R u113 Z2615 113),(R (R Z6780 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z569,Z4134,Z7730,Z569⟩,⟨(R u29 Z1468 29),Z5057,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2198,(R Z5589 u90 90),Z2198,Z2198⟩,⟨(R u113 Z2928 113),(R (R Z6936 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3392,Z7139,(R u1 Z37 1)⟩,⟨Z958,Z4336,Z958,Z958⟩,⟨Z1758,(R Z5209 u90 90),Z1758,Z1758⟩,⟨(R u109 Z2322 109),Z6038,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3649,(R (R Z7402 u16 16) u80 80),(R u65 Z227 65)⟩,⟨Z1102,Z4528,Z1102,Z1102⟩,⟨Z1868,(R Z5332 u103 103),Z1868,Z1868⟩,⟨(R u113 Z2508 113),Z6414,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z472,Z3858,(R (R Z7484 u16 16) u80 80),Z472⟩,⟨Z1384,Z4952,Z1384,Z1384⟩,⟨(R u120 Z2068 120),Z5459,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u113 Z2719 113),(R Z6805 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z600,Z4155,(R Z7753 u64 64),Z600⟩,⟨Z1500,Z5078,Z1500,Z1500⟩,⟨Z2223,(R (R Z5617 u90 90) u103 103),Z2223,Z2223⟩,⟨(R (R (R Z2998 u90 90) u124 124) u126 126),Z6966,(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z2998 u90 90) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3456,(R (R Z7189 u16 16) u80 80),(R u65 Z69 65)⟩,⟨Z989,Z4380,Z989,Z989⟩,⟨(R Z1812 u103 103),Z5229,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u109 Z2357 109),Z6102,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z290,Z3707,(R (R (R Z7422 u16 16) u64 64) u80 80),Z290⟩,⟨Z1148,(R Z4592 u103 103),Z1148,Z1148⟩,⟨Z1937,Z5358,Z1937,Z1937⟩,⟨(R u49 Z2526 49),Z6578,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z510 u90 90),(R Z3923 u90 90),Z7547,(R Z510 u90 90)⟩,⟨Z1410,Z4974,Z1410,Z1410⟩,⟨Z2150,(R Z5510 u90 90),Z2150,Z2150⟩,⟨Z2806,Z6842,Z2806,Z2806⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4195,Z7798,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1554 29),Z5103,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u60 Z2245 60),Z5673,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u60 Z3062 60),(R Z7008 u64 64),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3503,Z7245,(R u65 Z117 65)⟩,⟨Z1005,(R Z4429 u90 90),Z1005,Z1005⟩,⟨Z1829,Z5258,Z1829,Z1829⟩,⟨(R u127 (R u109 Z2420 109) 127),Z6182,(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩⟩,⟨⟨Z340,Z3739,(R (R Z7449 u16 16) u80 80),Z340⟩,⟨(R Z1198 u88 88),Z4651,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1968,(R Z5391 u103 103),Z1968,Z1968⟩,⟨(R u113 Z2558 113),(R Z6730 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z546,Z4083,Z7695,Z546⟩,⟨(R u60 Z1428 60),Z5005,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2175,Z5535,Z2175,Z2175⟩,⟨(R u120 Z2871 120),(R (R Z6886 u16 16) u80 80),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨(R Z746 u16 16),Z4220,(R Z7832 u64 64),(R Z746 u16 16)⟩,⟨Z1606,Z5133,Z1606,Z1606⟩,⟨(R u60 Z2262 60),(R Z5725 u103 103),(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨(R u127 Z3243 127),Z7061,(R u127 Z3243 127),(R u127 Z3243 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3328,Z7119,(R u65 Z23 65)⟩,⟨Z907,Z4316,Z907,Z907⟩,⟨Z1733,Z5173,Z1733,Z1733⟩,⟨(R u45 Z2301 45),Z5954,(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z187,Z3615,(R (R Z7301 u16 16) u80 80),Z187⟩,⟨(R Z1041 u88 88),Z4491,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1855,Z5315,Z1855,Z1855⟩,⟨(R Z2483 u80 80),(R (R Z6342 u16 16) u80 80),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨(R u65 Z434 65),Z3813,(R (R Z7471 u16 16) u80 80),(R u65 Z434 65)⟩,⟨Z1323,Z4928,Z1323,Z1323⟩,⟨Z2003,Z5443,Z2003,Z2003⟩,⟨(R u60 Z2648 60),(R (R Z6785 u16 16) u80 80),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z579,(R Z4139 u90 90),Z7735,Z579⟩,⟨(R u29 Z1475 29),Z5061,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2207,(R Z5593 u90 90),Z2207,Z2207⟩,⟨Z2946,(R (R Z6940 u16 16) u80 80),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3417,Z7146,(R u1 Z41 1)⟩,⟨Z967,Z4343,Z967,Z967⟩,⟨Z1762,Z5213,Z1762,Z1762⟩,⟨Z2329,Z6050,Z2329,Z2329⟩⟩,⟨⟨Z247,Z3656,(R (R Z7406 u16 16) u80 80),Z247⟩,⟨(R u24 Z1111 24),Z4536,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u45 Z1873 45),(R Z5340 u90 90),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2512 113),Z6434,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z483,Z3863,(R (R (R Z7488 u16 16) u64 64) u80 80),Z483⟩,⟨Z1391,Z4956,Z1391,Z1391⟩,⟨Z2083,Z5467,Z2083,Z2083⟩,⟨(R u62 Z2743 62),Z6815,(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨Z607,Z4162,Z7769,Z607⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5083,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨Z2231,(R (R Z5625 u90 90) u103 103),Z2231,Z2231⟩,⟨(R Z3025 u63 63),Z6985,(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3463,(R (R Z7194 u16 16) u80 80),(R u1 Z89 1)⟩,⟨Z993,Z4388,Z993,Z993⟩,⟨(R Z1817 u103 103),(R Z5237 u90 90),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u109 Z2364 109),Z6118,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R Z294 u72 72),Z3715,(R (R Z7437 u16 16) u80 80),(R Z294 u72 72)⟩,⟨(R u24 Z1154 24),Z4599,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1948,Z5366,Z1948,Z1948⟩,⟨(R u49 Z2530 49),Z6614,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z518,Z4054,Z7590,Z518⟩,⟨Z1414,(R Z4982 u90 90),Z1414,Z1414⟩,⟨Z2157,(R Z5514 u90 90),Z2157,Z2157⟩,⟨(R (R Z2811 u56 56) u63 63),Z6850,(R (R Z2811 u56 56) u63 63),(R (R Z2811 u56 56) u63 63)⟩⟩,⟨⟨(R Z694 u16 16),Z4200,(R Z7802 u64 64),(R Z694 u16 16)⟩,⟨(R u29 Z1565 29),(R Z5107 u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2249,(R Z5681 u103 103),Z2249,Z2249⟩,⟨(R u60 Z3072 60),Z7016,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3551,Z7251,(R u65 Z127 65)⟩,⟨Z1009,(R Z4436 u90 90),Z1009,Z1009⟩,⟨Z1833,Z5262,Z1833,Z1833⟩,⟨Z2440,Z6210,Z2440,Z2440⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3759,(R (R Z7453 u16 16) u80 80),(R (R Z349 u72 72) u103 103)⟩,⟨(R u24 Z1206 24),Z4675,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z1972,(R Z5418 u90 90),Z1972,Z1972⟩,⟨(R u49 Z2579 49),Z6739,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z551,(R Z4091 u103 103),Z7699,Z551⟩,⟨(R u60 Z1432 60),Z5014,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2179,Z5545,Z2179,Z2179⟩,⟨(R u120 Z2878 120),Z6892,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R Z771 u80 80),Z4226,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1654 u88 88),Z5141,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2272,Z5733,Z2272,Z2272⟩,⟨(R u127 (R Z3258 u125 125) 127),(R (R Z7069 u16 16) u80 80),(R u127 (R Z3258 u125 125) 127),(R u127 (R Z3258 u125 125) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3337,(R Z7127 u64 64),(R u65 Z27 65)⟩,⟨Z928,Z4326,Z928,Z928⟩,⟨Z1737,(R Z5195 u90 90),Z1737,Z1737⟩,⟨(R (R u45 Z2312 45) u61 61),Z5990,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩⟩,⟨⟨Z191,Z3620,Z7343,Z191⟩,⟨(R u93 Z1076 93),Z4516,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1859,Z5320,Z1859,Z1859⟩,⟨(R Z2487 u80 80),Z6358,(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨(R u65 Z447 65),Z3820,(R (R Z7475 u16 16) u80 80),(R u65 Z447 65)⟩,⟨Z1360,Z4932,Z1360,Z1360⟩,⟨(R u8 Z2034 8),Z5447,(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨(R u120 Z2666 120),(R (R Z6790 u16 16) u80 80),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R Z587 u16 16),Z4144,Z7742,(R Z587 u16 16)⟩,⟨(R u93 Z1486 93),(R Z5065 u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2212,(R Z5601 u90 90),Z2212,Z2212⟩,⟨(R u62 (R u60 Z2959 60) 62),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u62 (R u60 Z2959 60) 62),(R u62 (R u60 Z2959 60) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3433,Z7153,(R u1 Z45 1)⟩,⟨Z971,Z4351,Z971,Z971⟩,⟨Z1774,Z5217,Z1774,Z1774⟩,⟨(R u45 Z2333 45),Z6070,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R u8 Z261 8),Z3674,(R (R Z7412 u16 16) u80 80),(R u8 Z261 8)⟩,⟨Z1138,(R Z4560 u103 103),Z1138,Z1138⟩,⟨(R u109 Z1906 109),(R (R Z5344 u90 90) u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2517 113),Z6534,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z496,Z3873,Z7497,Z496⟩,⟨Z1396,Z4961,Z1396,Z1396⟩,⟨(R u109 Z2115 109),Z5475,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2757 u56 56),Z6831,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R Z616 u80 80),Z4167,Z7776,(R Z616 u80 80)⟩,⟨(R u29 Z1508 29),Z5091,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2237,(R Z5633 u90 90),Z2237,Z2237⟩,⟨(R u127 Z3043 127),Z6992,(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3489,(R (R Z7199 u16 16) u80 80),(R u1 Z99 1)⟩,⟨Z997,Z4395,Z997,Z997⟩,⟨Z1821,(R Z5241 u90 90),Z1821,Z1821⟩,⟨(R u45 Z2384 45),Z6142,(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨Z298,Z3721,(R (R Z7441 u16 16) u80 80),Z298⟩,⟨Z1186,Z4604,Z1186,Z1186⟩,⟨Z1954,(R Z5374 u103 103),Z1954,Z1954⟩,⟨(R u113 Z2550 113),Z6682,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z531,Z4063,(R Z7617 u64 64),Z531⟩,⟨Z1419,(R Z4986 u90 90),Z1419,Z1419⟩,⟨Z2162,Z5522,Z2162,Z2162⟩,⟨(R u127 (R u120 Z2818 120) 127),Z6860,(R u127 (R u120 Z2818 120) 127),(R u127 (R u120 Z2818 120) 127)⟩⟩,⟨⟨Z715,(R Z4204 u90 90),Z7818,Z715⟩,⟨(R u93 Z1582 93),(R Z5116 u90 90),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u60 Z2254 60),Z5708,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R (R u60 Z3077 60) u64 64),(R Z7021 u64 64),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩⟩,⟨⟨⟨Z141,Z3570,Z7259,Z141⟩,⟨Z1023,(R Z4443 u90 90),Z1023,Z1023⟩,⟨Z1837,Z5271,Z1837,Z1837⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z6310 u16 16) u80 80),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R u8 Z354 8),Z3763,(R (R Z7457 u16 16) u80 80),(R u8 Z354 8)⟩,⟨(R u24 (R u8 Z1215 8) 24),Z4907,(R u24 (R u8 Z1215 8) 24),(R u24 (R u8 Z1215 8) 24)⟩,⟨Z1976,(R Z5423 u103 103),Z1976,Z1976⟩,⟨(R u49 Z2591 49),(R Z6747 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z559,Z4099,Z7706,Z559⟩,⟨Z1447,Z5023,Z1447,Z1447⟩,⟨Z2184,Z5553,Z2184,Z2184⟩,⟨(R u120 (R Z2889 u88 88) 120),(R Z6900 u64 64),(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨Z776,Z4236,Z776,Z776⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z5149 u103 103),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨Z2279,Z5756,Z2279,Z2279⟩,⟨(R u127 (R Z3263 u125 125) 127),(R (R Z7074 u16 16) u80 80),(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3352,Z7131,(R u65 Z31 65)⟩,⟨(R Z933 u90 90),Z4331,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1753,Z5201,Z1753,Z1753⟩,⟨(R u109 Z2317 109),Z6006,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3639,(R Z7396 u64 64),(R u1 Z195 1)⟩,⟨(R u93 Z1088 93),(R Z4522 u103 103),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1864,Z5328,Z1864,Z1864⟩,⟨(R u49 Z2502 49),Z6378,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z460,Z3825,(R (R Z7480 u16 16) u80 80),Z460⟩,⟨Z1380,Z4941,Z1380,Z1380⟩,⟨(R u8 Z2043 8),Z5455,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨(R u49 Z2682 49),Z6795,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z593,Z4150,Z7749,Z593⟩,⟨(R u93 Z1491 93),Z5073,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2217,(R (R Z5609 u90 90) u103 103),Z2217,Z2217⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),Z6956,(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3451,(R Z7169 u64 64),(R u65 Z65 65)⟩,⟨Z984,Z4374,Z984,Z984⟩,⟨Z1789,Z5225,Z1789,Z1789⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6086,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩⟩,⟨⟨Z267,Z3682,(R (R Z7417 u16 16) u80 80),Z267⟩,⟨(R Z1143 u88 88),Z4568,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1930,Z5352,Z1930,Z1930⟩,⟨Z2522,Z6550,Z2522,Z2522⟩⟩,⟨⟨(R Z506 u90 90),Z3877,Z7517,(R Z506 u90 90)⟩,⟨Z1406,Z4969,Z1406,Z1406⟩,⟨(R u109 Z2128 109),(R Z5483 u103 103),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u120 Z2773 120),(R Z6838 u64 64),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4172,Z7784,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1529 93),Z5095,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2241,(R Z5655 u103 103),Z2241,Z2241⟩,⟨(R u60 Z3055 60),Z6998,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3496,Z7238,(R u1 Z103 1)⟩,⟨(R u24 Z1001 24),(R Z4425 u90 90),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1825,(R Z5250 u103 103),Z1825,Z1825⟩,⟨(R u45 Z2397 45),Z6157,(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨(R u8 Z308 8),Z3733,(R (R Z7445 u16 16) u80 80),(R u8 Z308 8)⟩,⟨Z1193,(R Z4627 u103 103),Z1193,Z1193⟩,⟨Z1962,(R Z5382 u103 103),Z1962,Z1962⟩,⟨(R u113 Z2554 113),Z6721,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z542,Z4074,Z7689,Z542⟩,⟨(R u60 Z1423 60),Z4997,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2170,Z5527,Z2170,Z2170⟩,⟨(R u127 Z2831 127),Z6866,(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨(R Z721 u80 80),Z4212,(R Z7826 u64 64),(R Z721 u80 80)⟩,⟨(R u127 (R u93 Z1592 93) 127),(R Z5120 u90 90),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u60 Z2258 60),Z5712,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R Z7053 u16 16) u80 80),(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3577,(R Z7291 u64 64),(R u8 Z160 8)⟩,⟨Z1030,(R Z4450 u90 90),Z1030,Z1030⟩,⟨Z1846,Z5280,Z1846,Z1846⟩,⟨Z2466,(R (R Z6321 u16 16) u80 80),Z2466,Z2466⟩⟩,⟨⟨(R u8 Z360 8),Z3769,(R (R Z7461 u16 16) u80 80),(R u8 Z360 8)⟩,⟨(R u29 Z1255 29),(R Z4913 u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1989,(R Z5431 u90 90),Z1989,Z1989⟩,⟨(R u113 Z2605 113),(R Z6763 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z563,Z4123,Z7712,Z563⟩,⟨(R (R Z1462 u90 90) u124 124),(R Z5031 u103 103),(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨Z2188,(R Z5561 u103 103),Z2188,Z2188⟩,⟨Z2893,(R Z6931 u64 64),Z2893,Z2893⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4262 u90 90),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5157 u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2289 u124 124),(R Z5789 u103 103),(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨(R u120 Z3310 120),(R (R Z7078 u16 16) u80 80),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38755 ok38755)
