import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1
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
private def s38940 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522847) (lf 9002947946860493013028) (lf 57349)) (node (lf 12416508069) (lf 107214061289518) (lf 12416508069) (lf 12416508069)) (node (lf 1035945575462789314) (lf 954875276826345502) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7852597349) (lf 1130533259983028262) (lf 7852597349) (lf 7852597349))) (node (node (lf 13355835527) (lf 3424599) (lf 1153049061109858372) (lf 13355835527)) (node (lf 1071961176664260774) (lf 1008918479804039244) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 130306155323533) (lf 9298077846437966217268) (lf 130306155323533) (lf 130306155323533)) (node (lf 16980484331) (lf 140754334302278) (lf 16980484331) (lf 16980484331))) (node (node (lf 95667109314694) (lf 1597470) (lf 95667109314694) (lf 95667109314694)) (node (lf 9076653869361651925142) (lf 105564793733166) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8117540287063797563540) (lf 1130534357481406472) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 68727329169461) (lf 7674584199774221926408) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 237595) (lf 918841536836894748) (lf 237595) (lf 237595)) (node (lf 1564735) (lf 864776894657314844) (lf 1564735) (lf 1564735)) (node (lf 16980353237) (lf 1130512368053829652) (lf 16980353237) (lf 16980353237)) (node (lf 14093884496544902398014) (lf 8781388847497343172622) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1138823) (lf 3457327) (lf 972891879862042662) (lf 1138823)) (node (lf 1400875) (lf 107214463942708) (lf 1400875) (lf 1400875)) (node (lf 12101532530700077006856) (lf 783720898397323308) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 15906676901) (lf 1130531062167699512) (lf 15906676901) (lf 15906676901))) (node (node (lf 13490004101) (lf 3539297) (lf 9076861042636729712710) (lf 13490004101)) (node (lf 16308953267) (lf 1135024766928781398) (lf 16308953267) (lf 16308953267)) (node (lf 43435743043599) (lf 8265042170506912530496) (lf 43435743043599) (lf 43435743043599)) (node (lf 9298226494919463764140) (lf 138004280311912) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10537312403) (lf 13087719478) (lf 10537312403) (lf 10537312403)) (node (lf 12953526453) (lf 123157382692916) (lf 12953526453) (lf 12953526453)) (node (lf 119311441649815) (lf 882790748511567884) (lf 119311441649815) (lf 119311441649815)) (node (lf 8523800679) (lf 9076689871766028861448) (lf 8523800679) (lf 8523800679))) (node (node (lf 10551816850382935736334) (lf 95662008287262) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 17114325167) (lf 9297942725255005323292) (lf 17114325167) (lf 17114325167)) (node (lf 8523603999) (lf 882790749182656534) (lf 8523603999) (lf 8523603999)) (node (lf 141304358772929) (lf 1153055654555844622) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 4630618117) (lf 3375425) (lf 9002947957855609290808) (lf 4630618117)) (node (lf 4094009357) (lf 954870335600754742) (lf 4094009357) (lf 4094009357)) (node (lf 128107668971721) (lf 9298023798844391161900) (lf 128107668971721) (lf 128107668971721)) (node (lf 16040927463) (lf 118760410406980) (lf 16040927463) (lf 16040927463))) (node (node (lf 42333143932933) (lf 3285391) (lf 1153055658985029712) (lf 42333143932933)) (node (lf 103915996881045) (lf 116558702215196) (lf 103915996881045) (lf 103915996881045)) (node (lf 14027432137) (lf 85221278965768) (lf 14027432137) (lf 14027432137)) (node (lf 140203773452463) (lf 1099005862830047336) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 47830836371475) (lf 14228414548) (lf 47830836371475) (lf 47830836371475)) (node (lf 1564843) (lf 117660629778496) (lf 1564843) (lf 1564843)) (node (lf 14564384981) (lf 140747891376140) (lf 14564384981) (lf 14564384981)) (node (lf 1112522164304265398) (lf 9076861008551869251592) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1400995) (lf 138551552344094) (lf 1400995) (lf 1400995)) (node (lf 1630403) (lf 783720896249823262) (lf 1630403) (lf 1630403)) (node (lf 17248821469) (lf 882795697320525860) (lf 17248821469) (lf 17248821469)) (node (lf 3514795) (lf 972867689532129302) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1006706695) (lf 3162443) (lf 9076689904751377694788) (lf 1006706695)) (node (lf 3154468903) (lf 1144019866924613667) (lf 3154468903) (lf 3154468903)) (node (lf 1679437) (lf 9371765740242601426990) (lf 1679437) (lf 1679437)) (node (lf 1908965) (lf 936857584546742342) (lf 1908965) (lf 1908965))) (node (node (lf 918828892453707908) (lf 3473789) (lf 1153056760107286632) (lf 918828892453707908)) (node (lf 65424633258007) (lf 16912449566) (lf 65424633258007) (lf 65424633258007)) (node (lf 46734814781461) (lf 1130494775062216712) (lf 46734814781461) (lf 46734814781461)) (node (lf 140753462165712) (lf 1130537662861443182) (lf 140753462165712) (lf 140753462165712))) (node (node (lf 12416376981) (lf 17046986878) (lf 12416376981) (lf 12416376981)) (node (lf 4094074909) (lf 14362001486) (lf 4094074909) (lf 4094074909)) (node (lf 1810587) (lf 1130531059349127182) (lf 1810587) (lf 1810587)) (node (lf 2089211) (lf 9076689873965052117004) (lf 2089211) (lf 2089211))) (node (node (lf 8412526040113556504708) (lf 107213927071788) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 117111478853765) (lf 1135002771930857502) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892581) (lf 1107975678689460260) (lf 1892581) (lf 1892581)) (node (lf 3195157) (lf 972878685588095012) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 90119) (lf 3260709) (lf 1062968270321975332) (lf 90119)) (node (lf 15637880999) (lf 1135002774548742190) (lf 15637880999) (lf 15637880999)) (node (lf 1035945575395639430) (lf 116553870327838) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7315693637) (lf 1107976778201088038) (lf 7315693637) (lf 7315693637))) (node (node (lf 7305658333200028598407) (lf 3391835) (lf 972891882009526342) (lf 7305658333200028598407)) (node (lf 8781505959233624260750) (lf 117658683621454) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8707854109071898132676) (lf 9372080995515052818484) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104127639725) (lf 1130531063778312272) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 12013707411) (lf 13087637548) (lf 12013707411) (lf 12013707411)) (node (lf 1515577) (lf 116559910174766) (lf 1515577) (lf 1515577)) (node (lf 9003002018649834291348) (lf 1130538755527983112) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 139104664461525) (lf 1153022668803866632) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1269899) (lf 963859940924637212) (lf 1269899) (lf 1269899)) (node (lf 8523358271) (lf 1144000075715035164) (lf 8523358271) (lf 8523358271)) (node (lf 16980353181) (lf 1044920335634071572) (lf 16980353181) (lf 16980353181)) (node (lf 141304358887647) (lf 972886380693209102) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 1204363) (lf 3309873) (lf 1062968270456193062) (lf 1204363)) (node (lf 11611234443) (lf 963869287243235380) (lf 11611234443) (lf 11611234443)) (node (lf 110514274869385) (lf 7527082324569524437036) (lf 110514274869385) (lf 110514274869385)) (node (lf 9003074085041038983332) (lf 1130534360702631992) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1006739467) (lf 3342691) (lf 1044953874765250640) (lf 1006739467)) (node (lf 31339638579237) (lf 1144037459110920259) (lf 31339638579237) (lf 31339638579237)) (node (lf 61028197523471) (lf 9298077853035035983936) (lf 61028197523471) (lf 61028197523471)) (node (lf 69826438291503) (lf 138004682965102) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10537312389) (lf 13087801408) (lf 10537312389) (lf 10537312389)) (node (lf 499739) (lf 109963377180726) (lf 499739) (lf 499739)) (node (lf 135804116164759) (lf 936833944040112140) (lf 135804116164759) (lf 135804116164759)) (node (lf 69826975162455) (lf 8707800026287440527368) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 1581213) (lf 100066497314846) (lf 1581213) (lf 1581213)) (node (lf 1441187619047702584) (lf 7822239228152575868956) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 139653010940118) (lf 936833944711200790) (lf 139653010940118) (lf 139653010940118)) (node (lf 1157564759124213952) (lf 9002839851673342902292) (lf 1157564759124213952) (lf 1157564759124213952)))) (node (node (node (lf 9463472261) (lf 3522881) (lf 1108004267937939512) (lf 9463472261)) (node (lf 95119232770189) (lf 1135007172595253302) (lf 95119232770189) (lf 95119232770189)) (node (lf 7969930299079227113608) (lf 9298059827641410191404) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16577847527) (lf 1062957274601717828) (lf 16577847527) (lf 16577847527))) (node (node (lf 95118293049483) (lf 3252619) (lf 1099005866923688040) (lf 95118293049483)) (node (lf 6936804533563976614036) (lf 139648446742556) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1728595) (lf 129752774959212) (lf 1728595) (lf 1728595)) (node (lf 16040960209) (lf 140753058881640) (lf 16040960209) (lf 16040960209))) (node (node (lf 10256777031044682629126) (lf 14362632278) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1466523) (lf 112163608428616) (lf 1466523) (lf 1466523)) (node (lf 123709622493385) (lf 738675560569667598) (lf 123709622493385) (lf 123709622493385)) (node (lf 7986913337) (lf 972858892767887372) (lf 7986913337) (lf 7986913337))) (node (node (lf 55528894341157) (lf 878297596391964716) (lf 55528894341157) (lf 55528894341157)) (node (lf 46734412161093) (lf 918828887084204062) (lf 46734412161093) (lf 46734412161093)) (node (lf 17248821457) (lf 936838887815544859) (lf 17248821457) (lf 17248821457)) (node (lf 3227913) (lf 9002839852772854530070) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1543626759) (lf 3490125) (lf 8707800059272789360708) (lf 1543626759)) (node (lf 7449468967) (lf 918844288233209928) (lf 7449468967) (lf 7449468967)) (node (lf 59928820162573) (lf 900815588220796974) (lf 59928820162573) (lf 59928820162573)) (node (lf 7449960523) (lf 1044943975603830854) (lf 7449960523) (lf 7449960523))) (node (node (lf 25840603750407) (lf 3383707) (lf 1153056760912593012) (lf 25840603750407)) (node (lf 93696104730989123407855638) (lf 100067101294636) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1531287650685304852) (lf 1130511267736879112) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 16443662547) (lf 140754334629998) (lf 16443662547) (lf 16443662547))) (node (node (lf 14563860617) (lf 85766403506204) (lf 14563860617) (lf 14563860617)) (node (lf 8389107741) (lf 123159530176596) (lf 8389107741) (lf 8389107741)) (node (lf 1826971) (lf 1098963530759962638) (lf 1826971) (lf 1826971)) (node (lf 14020088513050675347516) (lf 1153035863212032012) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10847144907794593103878) (lf 1008900880973979692) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 7822338331541218279556) (lf 864791188308672542) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1876131) (lf 1130504672680280102) (lf 1876131) (lf 1876131)) (node (lf 3277079) (lf 972885282657959972) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 548875) (lf 3211559) (lf 140751985213476) (lf 548875)) (node (lf 15637717129) (lf 819754092724666420) (lf 15637717129) (lf 15637717129)) (node (lf 40136939708425) (lf 1135023662652096542) (lf 40136939708425) (lf 40136939708425)) (node (lf 6778560549) (lf 882806692436803640) (lf 6778560549) (lf 6778560549))) (node (node (lf 1188989884648439812) (lf 3539291) (lf 1153035867104346182) (lf 1188989884648439812)) (node (lf 20401618988) (lf 138551552344142) (lf 20401618988) (lf 20401618988)) (node (lf 8707854107422429315212) (lf 7822284278442500816950) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906676909) (lf 1130534362313244752) (lf 15906676909) (lf 15906676909))) (node (node (lf 1220629) (lf 13087653934) (lf 1220629) (lf 1220629)) (node (lf 4362543157) (lf 139649654702126) (lf 4362543157) (lf 4362543157)) (node (lf 52232641372183) (lf 698136016963354636) (lf 52232641372183) (lf 52232641372183)) (node (lf 1135041812513980628) (lf 8560172030501967134728) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1279038238836817932) (lf 1134992876326379548) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 4228243487) (lf 774704903049543708) (lf 4228243487) (lf 4228243487)) (node (lf 6510338127) (lf 1130534358286712852) (lf 6510338127) (lf 6510338127)) (node (lf 9445881521099733975230) (lf 1153035863346249742) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 7158066364012550996100) (lf 3391797) (lf 9076861025044543668262) (lf 7158066364012550996100)) (node (lf 15771984011) (lf 1135014320561684532) (lf 15771984011) (lf 15771984011)) (node (lf 119310502125705) (lf 7527091331768779194412) (lf 119310502125705) (lf 119310502125705)) (node (lf 7047274567) (lf 1130538758749208632) (lf 7047274567) (lf 7047274567))) (node (node (lf 11476770955) (lf 3309929) (lf 1108004269548552272) (lf 11476770955)) (node (lf 64325255864341) (lf 94568469331996) (lf 64325255864341) (lf 64325255864341)) (node (lf 1712209) (lf 1144019866924728384) (lf 1712209) (lf 1712209)) (node (lf 13503584176538449985582) (lf 138005219836022) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 14295408773) (lf 13423370312) (lf 14295408773) (lf 14295408773)) (node (lf 1007679) (lf 117659958689846) (lf 1007679) (lf 1007679)) (node (lf 9076798002144061571270) (lf 1044920335097200652) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 135805995245751) (lf 1062968268442927112) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 15033958556) (lf 112163272884254) (lf 15033958556) (lf 15033958556)) (node (lf 17248559293) (lf 864776895597117468) (lf 17248559293) (lf 17248559293)) (node (lf 23623114846) (lf 1062934734277804054) (lf 23623114846) (lf 23623114846)) (node (lf 3219847) (lf 1153035863748902932) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10000375941) (lf 3227973) (lf 9076861034940148318264) (lf 10000375941)) (node (lf 130303739076749) (lf 1144014369366499382) (lf 130303739076749) (lf 130303739076749)) (node (lf 8560262142083443753096) (lf 8265060173910305767468) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16577781927) (lf 1098986071620747332) (lf 16577781927) (lf 16577781927))) (node (node (lf 112710479093893) (lf 3449251) (lf 1108015265201700972) (lf 112710479093893)) (node (lf 9002857884217955877012) (lf 12214255646) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14430150867) (lf 698136016694919176) (lf 14430150867) (lf 14430150867)) (node (lf 17248919785) (lf 1099008061853302892) (lf 17248919785) (lf 17248919785))) (node (node (lf 12282159239) (lf 15033720928) (lf 12282159239) (lf 12282159239)) (node (lf 2056347) (lf 139651399532616) (lf 2056347) (lf 2056347)) (node (lf 1008925627905638600) (lf 882790748645785614) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 206716105818168) (lf 972867688861040652) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 10773348927598900822020) (lf 878301994438541356) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 55531042021381) (lf 1135001672419213342) (lf 55531042021381) (lf 55531042021381)) (node (lf 942181) (lf 1044925283906158628) (lf 942181) (lf 942181)) (node (lf 3178765) (lf 1044953870872936470) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4764917767) (lf 3178833) (lf 1153035866970128452) (lf 4764917767)) (node (lf 91277957943849737030778894) (lf 954873085252239432) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 114912724082885) (lf 8264961099116549947444) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040943819) (lf 1071965573368102982) (lf 16040943819) (lf 16040943819))) (node (node (lf 9961593105863866925062) (lf 3539327) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 135802102669463) (lf 11543363628) (lf 135802102669463) (lf 135802102669463)) (node (lf 121510599237829) (lf 1130517864806744072) (lf 121510599237829) (lf 121510599237829)) (node (lf 16309182643) (lf 140754334679156) (lf 16309182643) (lf 16309182643))) (node (node (lf 1777813) (lf 783715955829489692) (lf 1777813) (lf 1777813)) (node (lf 16980123837) (lf 138552827412566) (lf 16980123837) (lf 16980123837)) (node (lf 2056395) (lf 698140415546802196) (lf 2056395) (lf 2056395)) (node (lf 141304224719069) (lf 1108004264985149452) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 11745419399) (lf 1144008871808172067) (lf 11745419399) (lf 11745419399)) (node (lf 1630279) (lf 1008906378532012062) (lf 1630279) (lf 1630279)) (node (lf 1892515) (lf 1130512369261789222) (lf 1892515) (lf 1892515)) (node (lf 3473693) (lf 8781541981979301953572) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1138821) (lf 3326247) (lf 7305793449980110340134) (lf 1138821)) (node (lf 127554490237064) (lf 900818886352863267) (lf 127554490237064) (lf 127554490237064)) (node (lf 57729796874309) (lf 6641611587432091074604) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638241477) (lf 936849887965347896) (lf 15638241477) (lf 15638241477))) (node (node (lf 1122439) (lf 3440993) (lf 1098997069622706246) (lf 1122439)) (node (lf 12282405043) (lf 1135023667417153620) (lf 12282405043) (lf 12282405043)) (node (lf 44535523106831) (lf 9371810780636921724982) (lf 44535523106831) (lf 44535523106831)) (node (lf 139104127590605) (lf 1130538760359821392) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 46731190509573) (lf 13087703092) (lf 46731190509573) (lf 46731190509573)) (node (lf 12953526455) (lf 112162266251316) (lf 12953526455) (lf 12953526455)) (node (lf 12618104422856248672278) (lf 1130493675819008012) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 9298262528114529304756) (lf 1153029265873731592) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 14832345229) (lf 94568939094046) (lf 14832345229) (lf 14832345229)) (node (lf 12953575599) (lf 7527055294175667142684) (lf 12953575599) (lf 12953575599)) (node (lf 8523604055) (lf 738675561106538518) (lf 8523604055) (lf 8523604055)) (node (lf 141304359002337) (lf 1108004265119367182) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 2483101701) (lf 3391803) (lf 1153029269094957112) (lf 2483101701)) (node (lf 7315234859) (lf 900827140072210486) (lf 7315234859) (lf 7315234859)) (node (lf 114912455598217) (lf 7527136367765052981292) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449927719) (lf 891820488761327684) (lf 7449927719) (lf 7449927719))) (node (node (lf 13624500363) (lf 3309933) (lf 8781713142954398154832) (lf 13624500363)) (node (lf 99517816152213) (lf 105563585773596) (lf 99517816152213) (lf 99517816152213)) (node (lf 53331750395977) (lf 9298113886230101524552) (lf 53331750395977) (lf 53331750395977)) (node (lf 17114718439) (lf 1062977065811017832) (lf 17114718439) (lf 17114718439))) (node (node (lf 117110136348821) (lf 1335374) (lf 117110136348821) (lf 117110136348821)) (node (lf 1548459) (lf 109964048269376) (lf 1548459) (lf 1548459)) (node (lf 9076798002144061472918) (lf 1130534357749841932) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 135805189939383) (lf 9076842994153359736840) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 352291) (lf 116561319460894) (lf 352291) (lf 352291)) (node (lf 581699) (lf 9371810766343270563868) (lf 581699) (lf 581699)) (node (lf 15101321425) (lf 1130538756467507222) (lf 15101321425) (lf 15101321425)) (node (lf 3350935) (lf 1153055654958497812) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221666949) (lf 3227975) (lf 972886384317087812) (lf 13221666949)) (node (lf 1062952877763674252) (lf 954868679756505152) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 15772262603) (lf 7084369475098456277038) (lf 15772262603) (lf 15772262603)) (node (lf 1621353597059760200) (lf 140750642249755) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 918820095354028164) (lf 3375485) (lf 140753864687732) (lf 918820095354028164)) (node (lf 34638441930775) (lf 639006) (lf 34638441930775) (lf 34638441930775)) (node (lf 14430134419) (lf 1130485978969063432) (lf 14430134419) (lf 14430134419)) (node (lf 1153052362330144976) (lf 1108015258960576620) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 118209782145159) (lf 16912769148) (lf 118209782145159) (lf 118209782145159)) (node (lf 4362575917) (lf 123158993305676) (lf 4362575917) (lf 4362575917)) (node (lf 1827037) (lf 936833944174329870) (lf 1827037) (lf 1827037)) (node (lf 1040507) (lf 7305793435686459179020) (lf 1040507) (lf 1040507))) (node (node (lf 12148056197) (lf 918828887084204067) (lf 12148056197) (lf 12148056197)) (node (lf 97926681115941660810297348) (lf 95662746484766) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 843811) (lf 1071946881670430756) (lf 843811) (lf 843811)) (node (lf 3211535) (lf 7674593222366639472676) (lf 3211535) (lf 3211535)))) (node (node (node (lf 11208302727) (lf 3424597) (lf 1098997069488488516) (lf 11208302727)) (node (lf 131404458746023) (lf 112163272900684) (lf 131404458746023) (lf 131404458746023)) (node (lf 130305886871693) (lf 7527172400960118521908) (lf 130305886871693) (lf 130305886871693)) (node (lf 1941613) (lf 1107994370387132486) (lf 1941613) (lf 1941613))) (node (node (lf 9597698182) (lf 10469531676) (lf 9597698182) (lf 9597698182)) (node (lf 135802505322663) (lf 138550008840236) (lf 135802505322663) (lf 135802505322663)) (node (lf 134705007206597) (lf 1130531058946473992) (lf 134705007206597) (lf 134705007206597)) (node (lf 7852679221) (lf 972854494452875272) (lf 7852679221) (lf 7852679221))) (node (node (lf 1777849) (lf 819744752848519196) (lf 1777849) (lf 1777849)) (node (lf 12684992669) (lf 139654889193596) (lf 12684992669) (lf 12684992669)) (node (lf 15101305037) (lf 1130494775867523092) (lf 15101305037) (lf 15101305037)) (node (lf 9445872513899808129212) (lf 972859992413749262) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 15503515783) (lf 900827139535339566) (lf 15503515783) (lf 15503515783)) (node (lf 98531217821732469624815622) (lf 954868679756480542) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1990819) (lf 138003206160422) (lf 1990819) (lf 1990819)) (node (lf 3408159) (lf 972891879727824932) (lf 3408159) (lf 3408159)))))) (node (node (node (node (node (lf 90117) (lf 3178789) (lf 9076734923155465437220) (lf 90117)) (node (lf 11208532105) (lf 963877534318641198) (lf 11208532105) (lf 11208532105)) (node (lf 963880284776317062) (lf 963882476215304222) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7047258181) (lf 1071947981182058534) (lf 7047258181) (lf 7047258181))) (node (node (lf 11208417415) (lf 3490135) (lf 9076861041537218084932) (lf 11208417415)) (node (lf 1071952929991475342) (lf 1135019269370642508) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 130306960629957) (lf 954862082686828596) (lf 130306960629957) (lf 130306960629957)) (node (lf 15906726093) (lf 118761215713360) (lf 15906726093) (lf 15906726093))) (node (node (lf 1543675923) (lf 11543085091) (lf 1543675923) (lf 1543675923)) (node (lf 9076626847213796245654) (lf 109962840309806) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9003002018649834406036) (lf 1098963530357309448) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 139104664576213) (lf 8707601867903835865096) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 253979) (lf 85767142006812) (lf 253979) (lf 253979)) (node (lf 4362592311) (lf 85767141703708) (lf 4362592311) (lf 4362592311)) (node (lf 14832803997) (lf 936833944576983060) (lf 14832803997) (lf 14832803997)) (node (lf 14093884496544365527102) (lf 972868788506902542) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1204359) (lf 3178801) (lf 8707800042780114944038) (lf 1204359)) (node (lf 3154485291) (lf 954862087988478004) (lf 3154485291) (lf 3154485291)) (node (lf 114912455614661) (lf 7895990184446622285868) (lf 114912455614661) (lf 114912455614661)) (node (lf 16443547845) (lf 1062950677531951160) (lf 16443547845) (lf 16443547845))) (node (node (lf 13490004101) (lf 3162467) (lf 1153051260267364422) (lf 13490004101)) (node (lf 16308920467) (lf 1144031964036055126) (lf 16308920467) (lf 16308920467)) (node (lf 61028197556239) (lf 918839882334961728) (lf 61028197556239) (lf 61028197556239)) (node (lf 1957999) (lf 129756868862060) (lf 1957999) (lf 1957999))) (node (node (lf 12147925139) (lf 12885426211) (lf 12147925139) (lf 12147925139)) (node (lf 1515701) (lf 138550545711156) (lf 1515701) (lf 1515701)) (node (lf 135804250415255) (lf 1130511268005314572) (lf 135804250415255) (lf 135804250415255)) (node (lf 8523800663) (lf 1153030365385375752) (lf 8523800663) (lf 8523800663))) (node (node (lf 10551960965571011592206) (lf 107214061027358) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1581121) (lf 9371729701549977747484) (lf 1581121) (lf 1581121)) (node (lf 15101321431) (lf 1130511268676403222) (lf 15101321431) (lf 15101321431)) (node (lf 17249050849) (lf 7305649324896429572116) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 2483200005) (lf 3408193) (lf 1153035866164822072) (lf 2483200005)) (node (lf 7315234829) (lf 963870386754863158) (lf 7315234829) (lf 7315234829)) (node (lf 119311039013001) (lf 9371810775139363586092) (lf 119311039013001) (lf 119311039013001)) (node (lf 16577798375) (lf 138003206406212) (lf 16577798375) (lf 16577798375))) (node (node (lf 42334217805837) (lf 3309935) (lf 1153056758496673872) (lf 42334217805837)) (node (lf 134702859460773) (lf 117658213859356) (lf 134702859460773) (lf 134702859460773)) (node (lf 15101206733) (lf 85221547401228) (lf 15101206733) (lf 15101206733)) (node (lf 1144045712696983726) (lf 1130537662458789992) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 47832446984211) (lf 14227767363) (lf 47832446984211) (lf 47832446984211)) (node (lf 1564827) (lf 123158187999296) (lf 1564827) (lf 1564827)) (node (lf 123709622509769) (lf 698139315632504846) (lf 123709622509769) (lf 123709622509769)) (node (lf 1144050110474928310) (lf 1153051256106614792) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 1466531) (lf 139648916504606) (lf 1466531) (lf 1466531)) (node (lf 1663171) (lf 810742494416699422) (lf 1663171) (lf 1663171)) (node (lf 141302345441489) (lf 1130511269615927332) (lf 141302345441489) (lf 141302345441489)) (node (lf 3547567) (lf 9076536757075279380502) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1543577607) (lf 3293515) (lf 1153030369411907652) (lf 1543577607)) (node (lf 3154468879) (lf 1144019866924638272) (lf 3154468879) (lf 3154468879)) (node (lf 42336231399437) (lf 7896071250339426730030) (lf 42336231399437) (lf 42336231399437)) (node (lf 1908937) (lf 1130517868967493702) (lf 1908937) (lf 1908937))) (node (node (lf 1171471) (lf 3506557) (lf 9076870070726705397868) (lf 1171471)) (node (lf 65424633159703) (lf 17046683678) (lf 65424633159703) (lf 65424633159703)) (node (lf 64327135043605) (lf 828747552714588168) (lf 64327135043605) (lf 64327135043605)) (node (lf 140753327947984) (lf 1108016360619688046) (lf 140753327947984) (lf 140753327947984))) (node (node (lf 1237129) (lf 17046683715) (lf 1237129) (lf 1237129)) (node (lf 8389107765) (lf 15033172046) (lf 8389107765) (lf 8389107765)) (node (lf 1827027) (lf 1062934733740933134) (lf 1827027) (lf 1827027)) (node (lf 2056435) (lf 1153030365653811212) (lf 2056435) (lf 2056435))) (node (node (lf 1368103) (lf 954870334929666092) (lf 1368103) (lf 1368103)) (node (lf 125908377247941) (lf 1144009971319816222) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925349) (lf 1130538757407031332) (lf 1925349) (lf 1925349)) (node (lf 3277077) (lf 9002839860469435924516) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 548871) (lf 3309861) (lf 1071975469576732708) (lf 548871)) (node (lf 15637733513) (lf 1135014320159031342) (lf 15637733513) (lf 15637733513)) (node (lf 1646665) (lf 117653516173342) (lf 1646665) (lf 1646665)) (node (lf 7315693605) (lf 1130538757541249062) (lf 7315693605) (lf 7315693605))) (node (node (lf 1122313) (lf 3440987) (lf 8560226107782356140102) (lf 1122313)) (node (lf 4362461229) (lf 117653516173379) (lf 4362461229) (lf 4362461229)) (node (lf 8117504253868195217548) (lf 7379562420672666271798) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 130307900154029) (lf 1062963871671484496) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 14161191059) (lf 11677319203) (lf 14161191059) (lf 14161191059)) (node (lf 35737953558581) (lf 117659421818926) (lf 35737953558581) (lf 35737953558581)) (node (lf 1761367) (lf 140747891343368) (lf 1761367) (lf 1761367)) (node (lf 139104664461493) (lf 7305793433487435923464) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1286173) (lf 963856087936163868) (lf 1286173) (lf 1286173)) (node (lf 4228309039) (lf 6420241642551826022428) (lf 4228309039) (lf 4228309039)) (node (lf 9298167940976408625308) (lf 1130531059751780372) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 140204310257855) (lf 1153030365788028942) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 1335435) (lf 3162419) (lf 1071975469710950438) (lf 1335435)) (node (lf 15772000427) (lf 963869282075697204) (lf 15772000427) (lf 15772000427)) (node (lf 119311039013063) (lf 9297969755648862617644) (lf 119311039013063) (lf 119311039013063)) (node (lf 1892455) (lf 1098979474550980664) (lf 1892455) (lf 1892455))) (node (node (lf 2885804043) (lf 3424613) (lf 1062968273274765392) (lf 2885804043)) (node (lf 64325255864371) (lf 1144052854756982908) (lf 64325255864371) (lf 64325255864371)) (node (lf 100949364644900102929465414) (lf 9371864829330008408128) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 69826438094895) (lf 134154915373172) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 12147990677) (lf 13422362659) (lf 12147990677) (lf 12147990677)) (node (lf 1007677) (lf 112162400469046) (lf 1007677) (lf 1007677)) (node (lf 135804653068487) (lf 1130517865075179532) (lf 135804653068487) (lf 135804653068487)) (node (lf 69826975031351) (lf 9076734907762302648328) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1843357) (lf 107214597963806) (lf 1843357) (lf 1843357)) (node (lf 12953575609) (lf 9297978754052024352796) (lf 12953575609) (lf 12953575609)) (node (lf 1843297) (lf 138003206029334) (lf 1843297) (lf 1843297)) (node (lf 3162371) (lf 972885281584218132) (lf 3162371) (lf 3162371)))) (node (node (node (lf 10000343173) (lf 3547567) (lf 140751985377336) (lf 10000343173)) (node (lf 130303739125925) (lf 1135014320695902262) (lf 130303739125925) (lf 130303739125925)) (node (lf 8560226109437932765320) (lf 9371846803936382615596) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040911047) (lf 1130533261996294212) (lf 16040911047) (lf 16040911047))) (node (node (lf 112710479093899) (lf 3375481) (lf 1108013066178445416) (lf 112710479093899)) (node (lf 9002857885867424759972) (lf 11543085086) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5839167571) (lf 130852286586990) (lf 5839167571) (lf 5839167571)) (node (lf 17248936169) (lf 140754334580840) (lf 17248936169) (lf 17248936169))) (node (node (lf 10256777044238822162438) (lf 14362001475) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 2056371) (lf 13422411848) (lf 2056371) (lf 2056371)) (node (lf 15101272277) (lf 1130493675953225742) (lf 15101272277) (lf 15101272277)) (node (lf 7986815033) (lf 972859992279531532) (lf 7986815033) (lf 7986815033))) (node (node (lf 55528357404677) (lf 810742501865848876) (lf 55528357404677) (lf 55528357404677)) (node (lf 42336097181701) (lf 94563234840606) (lf 42336097181701) (lf 42336097181701)) (node (lf 9445746397716005191888) (lf 936838890701586468) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3260681) (lf 972886381230080022) (lf 3260681) (lf 3260681)))) (node (node (node (lf 2617368583) (lf 3408207) (lf 8781587035567761784900) (lf 2617368583)) (node (lf 7449600047) (lf 109956397858851) (lf 7449600047) (lf 7449600047)) (node (lf 59928551661581) (lf 918829986730311726) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040960235) (lf 1130531063107223622) (lf 16040960235) (lf 16040960235))) (node (node (lf 43432789794823) (lf 3408255) (lf 43432789794823) (lf 43432789794823)) (node (lf 101717107957927) (lf 105564659515436) (lf 101717107957927) (lf 101717107957927)) (node (lf 1531287650685190164) (lf 891797947497889800) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 16443662515) (lf 1108019659154571380) (lf 16443662515) (lf 16443662515))) (node (node (lf 14564139159) (lf 107212852936732) (lf 14564139159) (lf 14564139159)) (node (lf 12953559221) (lf 138552693194836) (lf 12953559221) (lf 12953559221)) (node (lf 1728715) (lf 1107970730014720014) (lf 1728715) (lf 1728715)) (node (lf 1711436586065756220) (lf 1044953870201847820) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 10847144912192639614982) (lf 1135001672419213347) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8412634141899923931268) (lf 918834384642424862) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925351) (lf 882796796832153638) (lf 1925351) (lf 1925351)) (node (lf 3375389) (lf 7674737337554715590692) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 548883) (lf 3227943) (lf 9076861023945032040484) (lf 548883)) (node (lf 15637880969) (lf 878301994975412276) (lf 15637880969) (lf 15637880969)) (node (lf 57729796874311) (lf 1135024762163740702) (lf 57729796874311) (lf 57729796874311)) (node (lf 107598678076773038304034852) (lf 1130511270958104632) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 1188989884648439812) (lf 3318163) (lf 1044953874094161990) (lf 1188989884648439812)) (node (lf 1466419) (lf 963886874261880899) (lf 1466419) (lf 1466419)) (node (lf 8707854109071898083468) (lf 7896071254737473241142) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16980484301) (lf 1098992668690514000) (lf 16980484301) (lf 16980484301))) (node (node (lf 46731190509587) (lf 12080021539) (lf 46731190509587) (lf 46731190509587)) (node (lf 106115288719541) (lf 100067638165556) (lf 106115288719541) (lf 106115288719541)) (node (lf 65426780905495) (lf 698139315498287116) (lf 65426780905495) (lf 65426780905495)) (node (lf 1135041812513980596) (lf 8707745983091911983112) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1279055281468424212) (lf 1135014318951071772) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 8523341871) (lf 7895981168451274506268) (lf 8523341871) (lf 8523341871)) (node (lf 8523620447) (lf 1098963531162615828) (lf 8523620447) (lf 8523620447)) (node (lf 9445881521099197104318) (lf 1044953870336065550) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 1089541) (lf 3424565) (lf 1153052357631524902) (lf 1089541)) (node (lf 1417261) (lf 1144013272338382900) (lf 1417261) (lf 1417261)) (node (lf 128106595147913) (lf 7822239236948668891180) (lf 128106595147913) (lf 128106595147913)) (node (lf 7047274535) (lf 140749837656120) (lf 7047274535) (lf 7047274535))) (node (node (lf 13624254603) (lf 3342697) (lf 140751985573968) (lf 13624254603)) (node (lf 64324987297813) (lf 95667980976156) (lf 64324987297813) (lf 64324987297813)) (node (lf 44535523156041) (lf 9371900858127027437632) (lf 44535523156041) (lf 44535523156041)) (node (lf 13503584176538181550126) (lf 17181638811) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 14295670933) (lf 13690830883) (lf 14295670933) (lf 14295670933)) (node (lf 94905178124558540946620442) (lf 123157516910646) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 8191327264458147414166) (lf 1130531059214909452) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 140204310323415) (lf 1098997065461956616) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1335331) (lf 5235040286) (lf 1335331) (lf 1335331)) (node (lf 17248559289) (lf 7822284264148849655836) (lf 17248559289) (lf 17248559289)) (node (lf 193520556818512) (lf 1071941933532561430) (lf 193520556818512) (lf 193520556818512)) (node (lf 3227907) (lf 1062968269248233492) (lf 3227907) (lf 3227907)))) (node (node (node (lf 11074117765) (lf 3293509) (lf 1153055657374416952) (lf 11074117765)) (node (lf 846771849111306380) (lf 1144021519950659638) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 5302231115) (lf 1135001672419491884) (lf 5302231115) (lf 5302231115)) (node (lf 15503777959) (lf 1130537660042870852) (lf 15503777959) (lf 15503777959))) (node (node (lf 112711552835717) (lf 3539321) (lf 140753327816812) (lf 112711552835717)) (node (lf 9002857885867424645268) (lf 12885426206) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16309199059) (lf 1130481580922486792) (lf 16309199059) (lf 16309199059)) (node (lf 15906709713) (lf 1130537662727225452) (lf 15906709713) (lf 15906709713))) (node (node (lf 14429642887) (lf 15033172035) (lf 14429642887) (lf 14429642887)) (node (lf 9224227824150015983770) (lf 13690847308) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 778323) (lf 1130511268139532302) (lf 778323) (lf 778323)) (node (lf 206716105719864) (lf 1153011673955860492) (lf 206716105719864) (lf 206716105719864))) (node (node (lf 12148121765) (lf 900814494413422636) (lf 12148121765) (lf 12148121765)) (node (lf 97926681115943860034904130) (lf 1144008871808172062) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 827459) (lf 1130531060825522212) (lf 827459) (lf 827459)) (node (lf 3195149) (lf 1062968269382451222) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4765048839) (lf 3211601) (lf 1044953873959944260) (lf 4765048839)) (node (lf 96218744414351) (lf 963880282359513160) (lf 96218744414351) (lf 96218744414351)) (node (lf 114912724082829) (lf 9297978767246163886132) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040943787) (lf 1130534361642156102) (lf 16040943787) (lf 16040943787))) (node (node (lf 9961593105864873598986) (lf 98966985793588) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 100617327796375) (lf 116559775957036) (lf 100617327796375) (lf 100617327796375)) (node (lf 134704738771141) (lf 118757658787848) (lf 134704738771141) (lf 134704738771141)) (node (lf 9224480056519836713138) (lf 140753998143606) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14564139157) (lf 783712101566103580) (lf 14564139157) (lf 14564139157)) (node (lf 12685058221) (lf 139652339056726) (lf 12685058221) (lf 12685058221)) (node (lf 1663131) (lf 738675560972320788) (lf 1663131) (lf 1663131)) (node (lf 9445872513900345131228) (lf 140751985016844) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 15503581351) (lf 1144021519279570988) (lf 15503581351) (lf 15503581351)) (node (lf 47834058006599) (lf 1135007169977434142) (lf 47834058006599) (lf 47834058006599)) (node (lf 1990891) (lf 936839992360697894) (lf 1990891) (lf 1990891)) (node (lf 3490077) (lf 9002902910864219226148) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1204357) (lf 3195179) (lf 7674728331454972461094) (lf 1204357)) (node (lf 1044936279761125512) (lf 900827139937992756) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 44535120437257) (lf 6715398563727063498796) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638241445) (lf 1130517868027969592) (lf 15638241445) (lf 15638241445))) (node (node (lf 13490004103) (lf 3473761) (lf 1108004268877463622) (lf 13490004103)) (node (lf 12148170899) (lf 1144030862041055299) (lf 12148170899) (lf 12148170899)) (node (lf 61029271347279) (lf 7896107283534492270646) (lf 61029271347279) (lf 61029271347279)) (node (lf 139104127590573) (lf 140751448268880) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 46732801187861) (lf 12214255651) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953526455) (lf 12080234548) (lf 12953526455) (lf 12953526455)) (node (lf 119311441748167) (lf 747682759690207244) (lf 119311441748167) (lf 119311441748167)) (node (lf 1135041811574325428) (lf 7674737322161552801800) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 121506572181645) (lf 107213926793246) (lf 121506572181645) (lf 121506572181645)) (node (lf 17114341567) (lf 783712102304301084) (lf 17114341567) (lf 17114341567)) (node (lf 6376054815) (lf 1130493676490096662) (lf 6376054815) (lf 6376054815)) (node (lf 141304359002305) (lf 140751985033230) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 4630585349) (lf 3506491) (lf 972886383511781432) (lf 4630585349)) (node (lf 59926403964941) (lf 918841538581725238) (lf 59926403964941) (lf 59926403964941)) (node (lf 128107668906181) (lf 864785691690139692) (lf 128107668906181) (lf 128107668906181)) (node (lf 7986798663) (lf 1130512371275055172) (lf 7986798663) (lf 7986798663))) (node (node (lf 7453250302387237781643) (lf 3162479) (lf 9076861048134287851600) (lf 7453250302387237781643)) (node (lf 101716973625493) (lf 109961632350236) (lf 101716973625493) (lf 101716973625493)) (node (lf 1513254010252525640) (lf 9298122895628379537484) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 16040911023) (lf 1130533264412213352) (lf 16040911023) (lf 16040911023))) (node (node (lf 7822230220957683957892) (lf 639043) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1548443) (lf 112163071557696) (lf 1548443) (lf 1548443)) (node (lf 9076798001593970114710) (lf 1098963530625744908) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1144050111280365782) (lf 1153049057083326472) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 417827) (lf 117660831105054) (lf 417827) (lf 417827)) (node (lf 614467) (lf 7527172387765978988572) (lf 614467) (lf 614467)) (node (lf 17248821471) (lf 140754333909014) (lf 17248821471) (lf 17248821471)) (node (lf 3416479) (lf 6789140491931134230550) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13221798021) (lf 3293511) (lf 8560181070686570725444) (lf 13221798021)) (node (lf 8707709974640019669132) (lf 963875879145463872) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13758980235) (lf 7379517380278345973806) (lf 13758980235) (lf 13758980235)) (node (lf 15638257865) (lf 140750642962500) (lf 15638257865) (lf 15638257865))) (node (node (lf 918828891447050372) (lf 3391869) (lf 140753998905462) (lf 918828891447050372)) (node (lf 31339772698647) (lf 14227767326) (lf 31339772698647) (lf 31339772698647)) (node (lf 16309182611) (lf 738675560167014408) (lf 16309182611) (lf 16309182611)) (node (lf 140753462198504) (lf 1130538762238869612) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 963870385950048390) (lf 16912449603) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4362575901) (lf 138552156323916) (lf 4362575901) (lf 4362575901)) (node (lf 1810643) (lf 1130517865209397262) (lf 1810643) (lf 1810643)) (node (lf 1007731) (lf 972885281047347212) (lf 1007731) (lf 1007731))) (node (node (lf 15369412773) (lf 918828892922937388) (lf 15369412773) (lf 15369412773)) (node (lf 97926681115943859833552900) (lf 954858784151683102) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 876611) (lf 1130534359360454692) (lf 876611) (lf 876611)) (node (lf 3244303) (lf 972868789983297572) (lf 3244303) (lf 3244303)))) (node (node (node (lf 13355786375) (lf 3539285) (lf 140751985475652) (lf 13355786375)) (node (lf 131403384938639) (lf 954875284275494988) (lf 131403384938639) (lf 131403384938639)) (node (lf 121510062301381) (lf 8265042163909842763828) (lf 121510062301381) (lf 121510062301381)) (node (lf 68726792478797) (lf 1130538759688732742) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 95667109314694) (lf 13087506460) (lf 95667109314694) (lf 95667109314694)) (node (lf 135801968320663) (lf 139649520484396) (lf 135801968320663) (lf 135801968320663)) (node (lf 121510330671253) (lf 1062934733338279944) (lf 121510330671253) (lf 121510330671253)) (node (lf 8389566549) (lf 8707493781512778776584) (lf 8389566549) (lf 8389566549))) (node (node (lf 14564139145) (lf 864780749122306076) (lf 14564139145) (lf 14564139145)) (node (lf 16980091053) (lf 774704900767727644) (lf 16980091053) (lf 16980091053)) (node (lf 16980386013) (lf 882790749048438804) (lf 16980386013) (lf 16980386013)) (node (lf 9335178535360133824700) (lf 6125057700878335901710) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 100617059360903) (lf 918829992434565166) (lf 100617059360903) (lf 100617059360903)) (node (lf 98531217821735768159698950) (lf 963875879145439262) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8929278100447367282850) (lf 1044926383417786406) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3440927) (lf 8560226089090658467876) (lf 3440927) (lf 3440927)))))) (node (node (node (node (node (lf 155653) (lf 3195173) (lf 1153035864822644772) (lf 155653)) (node (lf 15637733541) (lf 1008901980485435427) (lf 15637733541) (lf 15637733541)) (node (lf 1035937878814244998) (lf 1135019264605519902) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7047258149) (lf 1098969578946330662) (lf 7047258149) (lf 7047258149))) (node (node (lf 13355901063) (lf 3539287) (lf 1153051260133146692) (lf 13355901063)) (node (lf 1071961176664260750) (lf 1144026468625399884) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 121509793800333) (lf 8265096207105371308084) (lf 121509793800333) (lf 121509793800333)) (node (lf 15906726061) (lf 138003206504528) (lf 15906726061) (lf 15906726061))) (node (node (lf 3422740499) (lf 11544059948) (lf 3422740499) (lf 3422740499)) (node (lf 9076653869361651826838) (lf 112161863598126) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9002984002601856041108) (lf 1130537656016338952) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 139104664576181) (lf 8707610875103090622472) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1286299) (lf 107212853329948) (lf 1286299) (lf 1286299)) (node (lf 4362592303) (lf 954848888546902044) (lf 4362592303) (lf 4362592303)) (node (lf 16980353229) (lf 118757658886164) (lf 16980353229) (lf 16980353229)) (node (lf 115457101795695841518534718) (lf 1153012773601722382) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1335431) (lf 3211569) (lf 1153035864956862502) (lf 1335431)) (node (lf 90068884478223274941366282) (lf 954862082686738484) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 119310502125765) (lf 7084360466799689891884) (lf 119310502125765) (lf 119310502125765)) (node (lf 16443547813) (lf 1130533261190987832) (lf 16443547813) (lf 16443547813))) (node (node (lf 1646729) (lf 3195235) (lf 1153055658313941062) (lf 1646729)) (node (lf 8929043885775664726162) (lf 1144031961552699459) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 61029271330887) (lf 7822338327135587500096) (lf 61029271330887) (lf 61029271330887)) (node (lf 69826438324303) (lf 138004548747372) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 14295408787) (lf 12886237248) (lf 14295408787) (lf 14295408787)) (node (lf 1581241) (lf 139650057355316) (lf 1581241) (lf 1581241)) (node (lf 135804116164807) (lf 891797947766325260) (lf 135804116164807) (lf 135804116164807)) (node (lf 8523800631) (lf 972891877848776712) (lf 8523800631) (lf 8523800631))) (node (node (lf 10551960982613777399830) (lf 98966985670686) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4362592313) (lf 7084369465202851627036) (lf 4362592313) (lf 4362592313)) (node (lf 17114603743) (lf 891797948437413910) (lf 17114603743) (lf 17114603743)) (node (lf 17249050817) (lf 7674584206371291693076) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 4630683653) (lf 3440961) (lf 1044953873154637880) (lf 4630683653)) (node (lf 59926403915789) (lf 963870381587324982) (lf 59926403915789) (lf 59926403915789)) (node (lf 128107668906121) (lf 7527172396562072010796) (lf 128107668906121) (lf 128107668906121)) (node (lf 15638257863) (lf 1044942876092203076) (lf 15638257863) (lf 15638257863))) (node (node (lf 9887797112474035109892) (lf 3342703) (lf 1062977069904658536) (lf 9887797112474035109892)) (node (lf 134702859460757) (lf 123155772080156) (lf 134702859460757) (lf 134702859460757)) (node (lf 15101206729) (lf 90170356359204) (lf 15101206729) (lf 15101206729)) (node (lf 16040960233) (lf 1108013062084804712) (lf 16040960233) (lf 16040960233))) (node (node (lf 47832447049751) (lf 14228676692) (lf 47832447049751) (lf 47832447049751)) (node (lf 2056383) (lf 138551351017536) (lf 2056383) (lf 2056383)) (node (lf 15101272279) (lf 698140415144149006) (lf 15101272279) (lf 15101272279)) (node (lf 9372058511608756486326) (lf 1153055654153191432) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1351717) (lf 139651063988254) (lf 1351717) (lf 1351717)) (node (lf 1728707) (lf 819749693805658142) (lf 1728707) (lf 1728707)) (node (lf 15101272273) (lf 891802896575283236) (lf 15101272273) (lf 15101272273)) (node (lf 3178761) (lf 972868789043773462) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2617319431) (lf 3391821) (lf 972891881875308612) (lf 2617319431)) (node (lf 7449468971) (lf 918844280247222307) (lf 7449468971) (lf 7449468971)) (node (lf 59928820162629) (lf 9371810776238875213870) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449976939) (lf 118760544624710) (lf 7449976939) (lf 7449976939))) (node (node (lf 25840603750411) (lf 3539325) (lf 9076897092324469669996) (lf 25840603750411)) (node (lf 93694038668630720082395158) (lf 95669054717996) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1531287650685304900) (lf 1130504670667014152) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 1990771) (lf 1130538762373087342) (lf 1990771) (lf 1990771))) (node (node (lf 1515671) (lf 17047249022) (lf 1515671) (lf 1515671)) (node (lf 4094009373) (lf 16912449614) (lf 4094009373) (lf 4094009373)) (node (lf 1827019) (lf 1071941932995690510) (lf 1827019) (lf 1827019)) (node (lf 2056427) (lf 972891878117212172) (lf 2056427) (lf 2056427))) (node (node (lf 10846928735012479320070) (lf 963864884029186092) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 117111747289221) (lf 918833285130780702) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990885) (lf 140748495478820) (lf 1990885) (lf 1990885)) (node (lf 3162391) (lf 9076626836764408348708) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 155659) (lf 3326245) (lf 1098997067341004836) (lf 155659)) (node (lf 12416491657) (lf 1144009973803499566) (lf 12416491657) (lf 12416491657)) (node (lf 44535120453701) (lf 138546787237918) (lf 44535120453701) (lf 44535120453701)) (node (lf 7852564549) (lf 140748629696550) (lf 7852564549) (lf 7852564549))) (node (node (lf 145136138895364) (lf 3473755) (lf 8707800060372300988486) (lf 145136138895364)) (node (lf 20401471532) (lf 117660831105102) (lf 20401471532) (lf 20401471532)) (node (lf 8707800064226900869260) (lf 7527136373262611120182) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16980484325) (lf 1130533262801600592) (lf 16980484325) (lf 16980484325))) (node (node (lf 14161436819) (lf 11678277678) (lf 14161436819) (lf 14161436819)) (node (lf 3825655861) (lf 123156980039726) (lf 3825655861) (lf 3825655861)) (node (lf 47834326425623) (lf 140746616168456) (lf 47834326425623) (lf 47834326425623)) (node (lf 139104664330421) (lf 7674728314962298044424) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 33537050976269) (lf 1008892084880957468) (lf 33537050976269) (lf 33537050976269)) (node (lf 4228309023) (lf 6715389547731715719196) (lf 4228309023) (lf 4228309023)) (node (lf 1826911) (lf 1062934734143586324) (lf 1826911) (lf 1826911)) (node (lf 9445881521099734106334) (lf 972891878251429902) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1597579) (lf 3195187) (lf 1108004266729979942) (lf 1597579)) (node (lf 11745452171) (lf 1008905283517022260) (lf 11745452171) (lf 11745452171)) (node (lf 128107132035271) (lf 9371756731943835041836) (lf 128107132035271) (lf 128107132035271)) (node (lf 7449944167) (lf 1130537659237564472) (lf 7449944167) (lf 7449944167))) (node (node (lf 5033287691) (lf 3178857) (lf 1071975472529522768) (lf 5033287691)) (node (lf 31339638464533) (lf 1144052856904466556) (lf 31339638464533) (lf 31339638464533)) (node (lf 100948774286038799349235726) (lf 954868679756595264) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 13503584176538450182190) (lf 138005085618292) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 14295474325) (lf 13423108168) (lf 14295474325) (lf 14295474325)) (node (lf 516147) (lf 12214452278) (lf 516147) (lf 516147)) (node (lf 122609976533143) (lf 118757658820620) (lf 122609976533143) (lf 122609976533143)) (node (lf 140204310421719) (lf 1153035862943596552) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 15101075613) (lf 107215269134366) (lf 15101075613) (lf 15101075613)) (node (lf 17248559295) (lf 9371765730346996776988) (lf 17248559295) (lf 17248559295)) (node (lf 193520556818512) (lf 1044920335768289302) (lf 193520556818512) (lf 193520556818512)) (node (lf 3187075) (lf 972886381095862292) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11074084997) (lf 3178821) (lf 1153049060304551992) (lf 11074084997)) (node (lf 103915460010125) (lf 1144014369366392867) (lf 103915460010125) (lf 103915460010125)) (node (lf 8560262138234951729288) (lf 918828887218683948) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040911015) (lf 1071964473856475204) (lf 16040911015) (lf 16040911015))) (node (node (lf 112711552835723) (lf 3408249) (lf 140753059381352) (lf 112711552835723)) (node (lf 9002857885867424759956) (lf 11677319198) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 7718215763) (lf 698134917183275016) (lf 7718215763) (lf 7718215763)) (node (lf 16040927441) (lf 1071986464089030764) (lf 16040927441) (lf 16040927441))) (node (node (lf 12282159251) (lf 14362894422) (lf 12282159251) (lf 12282159251)) (node (lf 1400987) (lf 123158724870216) (lf 1400987) (lf 1400987)) (node (lf 14564368585) (lf 747682759824424974) (lf 14564368585) (lf 14564368585)) (node (lf 7852597305) (lf 7305649320498383061004) (lf 7852597305) (lf 7852597305))) (node (node (lf 10773132750418740527108) (lf 810742495423397932) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 55531042086981) (lf 954857684640038942) (lf 55531042086981) (lf 55531042086981)) (node (lf 843877) (lf 118758262923300) (lf 843877) (lf 843877)) (node (lf 3293449) (lf 972891878788300822) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4764852231) (lf 3457359) (lf 9002947964452679057476) (lf 4764852231)) (node (lf 7449468943) (lf 109962102161480) (lf 7449468943) (lf 7449468943)) (node (lf 12248998395249496195084) (lf 7896125293534955274286) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 15906726091) (lf 1062958374113345606) (lf 15906726091) (lf 15906726091))) (node (node (lf 43433863667727) (lf 3441023) (lf 43433863667727) (lf 43433863667727)) (node (lf 101717107859607) (lf 109962706092076) (lf 101717107859607) (lf 101717107859607)) (node (lf 134704470319301) (lf 1130512367248523272) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577880275) (lf 1130538762775740532) (lf 16577880275) (lf 16577880275))) (node (node (lf 1220745) (lf 774708756574732316) (lf 1220745) (lf 1220745)) (node (lf 12953559213) (lf 139652204838996) (lf 12953559213) (lf 12953559213)) (node (lf 2056403) (lf 140747891392526) (lf 2056403) (lf 2056403)) (node (lf 1711436586065690684) (lf 1062968268711362572) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 88859811120685952352403462) (lf 1135001675037114412) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8412670170696942895236) (lf 100060793061406) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990887) (lf 1130511269750145062) (lf 1990887) (lf 1990887)) (node (lf 3391773) (lf 972886382169604132) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260711) (lf 1153055656032239652) (lf 77978150488493595035746308)) (node (lf 101166211170440) (lf 864790095440904244) (lf 101166211170440) (lf 101166211170440)) (node (lf 44535120453641) (lf 1144031961552699422) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906709733) (lf 891813891691561016) (lf 15906709733) (lf 15906709733))) (node (node (lf 145140366778374) (lf 3375457) (lf 1062968272603676742) (lf 145140366778374)) (node (lf 3691421747) (lf 1008922877850550356) (lf 3691421747) (lf 3691421747)) (node (lf 61028331806795) (lf 8265006136212335362102) (lf 61028331806795) (lf 61028331806795)) (node (lf 16980484269) (lf 1130537660848177232) (lf 16980484269) (lf 16980484269))) (node (node (lf 46732801122323) (lf 12080930868) (lf 46732801122323) (lf 46732801122323)) (node (lf 12416639157) (lf 105565196386356) (lf 12416639157) (lf 12416639157)) (node (lf 12618104422856248672326) (lf 698140415009931276) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 1135041812513849524) (lf 8781532959386884407304) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 1279055281468424204) (lf 1144000075715338268) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 8523341855) (lf 9371720694350722990108) (lf 8523341855) (lf 8523341855)) (node (lf 6510338079) (lf 1107970730417373204) (lf 6510338079) (lf 6510338079)) (node (lf 9408965512754617893054) (lf 1062968268845580302) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 872488965) (lf 3424567) (lf 972885284000137272) (lf 872488965)) (node (lf 3020251173) (lf 1144013269854871604) (lf 3020251173) (lf 3020251173)) (node (lf 119311039013061) (lf 9297978762848117375020) (lf 119311039013061) (lf 119311039013061)) (node (lf 7986864231) (lf 140749837393976) (lf 7986864231) (lf 7986864231))) (node (node (lf 11476787339) (lf 3195245) (lf 9076843033735778336848) (lf 11476787339)) (node (lf 93091568025198314593337380) (lf 98966515908636) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 53331750412365) (lf 9371909865326282195008) (lf 53331750412365) (lf 53331750412365)) (node (lf 17114718443) (lf 17181638779) (lf 17114718443) (lf 17114718443))) (node (node (lf 99516339626117) (lf 13690830915) (lf 99516339626117) (lf 99516339626117)) (node (lf 1564861) (lf 138550679928886) (lf 1564861) (lf 1564861)) (node (lf 9076798002144061571222) (lf 1062934733606715404) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 140204310323383) (lf 140751984984072) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 303139) (lf 13086867486) (lf 303139) (lf 303139)) (node (lf 1153027620231151800) (lf 7896071240443822080028) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 23623114832) (lf 1130534358420930582) (lf 23623114832) (lf 23623114832)) (node (lf 3260675) (lf 1098997066267262996) (lf 3260675) (lf 3260675)))) (node (node (node (lf 13221601413) (lf 3342661) (lf 1153056756886061112) (lf 13221601413)) (node (lf 1062952877763674276) (lf 918839882200645667) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 5302214667) (lf 9371900847131911159852) (lf 5302214667) (lf 5302214667)) (node (lf 9076870068535266164902) (lf 1107993270875504708) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 112711552966797) (lf 3187075) (lf 140753462034542) (lf 112711552966797)) (node (lf 1499191) (lf 13422362654) (lf 1499191) (lf 1499191)) (node (lf 14295916691) (lf 698139315229851656) (lf 14295916691) (lf 14295916691)) (node (lf 17248919761) (lf 1108015258624950299) (lf 17248919761) (lf 17248919761))) (node (node (lf 14429905047) (lf 15033983072) (lf 14429905047) (lf 14429905047)) (node (lf 1548349) (lf 116561923440716) (lf 1548349) (lf 1548349)) (node (lf 680011) (lf 891797947900542990) (lf 680011) (lf 680011)) (node (lf 206715971502136) (lf 972878683977482252) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 11611185285) (lf 900814488306475052) (lf 11611185285) (lf 11611185285)) (node (lf 97926090784102505085681668) (lf 819750793317302302) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 876647) (lf 1062939682415673380) (lf 876647) (lf 876647)) (node (lf 3244301) (lf 9076861016248450646038) (lf 3244301) (lf 3244301)))) (node (node (node (lf 9597689991) (lf 3244369) (lf 1062968272469459012) (lf 9597689991)) (node (lf 131403384971431) (lf 963880284506996808) (lf 131403384971431) (lf 131403384971431)) (node (lf 130305886871749) (lf 7379562419573154644020) (lf 130305886871749) (lf 130305886871749)) (node (lf 15772246187) (lf 1098987171132375110) (lf 15772246187) (lf 15772246187))) (node (node (lf 9961593105864873598982) (lf 116561319460899) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 135801968418983) (lf 117659287601196) (lf 135801968418983) (lf 135801968418983)) (node (lf 119311307415701) (lf 138003205914632) (lf 119311307415701) (lf 119311307415701)) (node (lf 2007157) (lf 140754334695542) (lf 2007157) (lf 2007157))) (node (node (lf 1515657) (lf 878297595318222876) (lf 1515657) (lf 1515657)) (node (lf 12685058205) (lf 138553498501216) (lf 12685058205) (lf 12685058205)) (node (lf 9224371956932425629850) (lf 1130493676355878932) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9445872513900345131196) (lf 9076861010750892507148) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 12282290311) (lf 878300895061114926) (lf 12282290311) (lf 12282290311)) (node (lf 98530627489893313900199942) (lf 1144014369366392862) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1925315) (lf 1130517866820010022) (lf 1925315) (lf 1925315)) (node (lf 3522845) (lf 9076689887159191650340) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1335429) (lf 3260715) (lf 972885282792177702) (lf 1335429)) (node (lf 127555698213000) (lf 918841538447507508) (lf 127555698213000) (lf 127555698213000)) (node (lf 57729259970569) (lf 7379481350381815316524) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443613413) (lf 138003206307896) (lf 16443613413) (lf 16443613413))) (node (node (lf 13490004103) (lf 3490145) (lf 140751985492038) (lf 13490004103)) (node (lf 16308936883) (lf 1008923970718318659) (lf 16308936883) (lf 16308936883)) (node (lf 61028331806735) (lf 9298113876334496874550) (lf 61028331806735) (lf 61028331806735)) (node (lf 130307497500845) (lf 140754334384208) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10182836931262867980292) (lf 12215148598) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1515703) (lf 116560312827956) (lf 1515703) (lf 1515703)) (node (lf 122610110881991) (lf 1130494775330652172) (lf 122610110881991) (lf 122610110881991)) (node (lf 2023543) (lf 972886380290555912) (lf 2023543) (lf 2023543))) (node (node (lf 8117414155484147122316) (lf 95660598911006) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12819292335) (lf 7822203199355556839452) (lf 12819292335) (lf 12819292335)) (node (lf 8523604047) (lf 747682760361295894) (lf 8523604047) (lf 8523604047)) (node (lf 17249067233) (lf 9076861011850404134926) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 1409392645) (lf 3522875) (lf 9002902921859335503928) (lf 1409392645)) (node (lf 3020201997) (lf 107214598160438) (lf 3020201997) (lf 3020201997)) (node (lf 119310502109321) (lf 7822284272944942678060) (lf 119310502109321) (lf 119310502109321)) (node (lf 7986798631) (lf 936856485035114564) (lf 7986798631) (lf 7986798631))) (node (node (lf 1155085) (lf 3211631) (lf 1153051260938453072) (lf 1155085)) (node (lf 134702591025317) (lf 112160655638556) (lf 134702591025317) (lf 134702591025317)) (node (lf 1513262256791060552) (lf 9298167936022699835476) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 17114718383) (lf 1071984265065775208) (lf 17114718383) (lf 17114718383))) (node (node (lf 1237015) (lf 1597518) (lf 1237015) (lf 1237015)) (node (lf 2056381) (lf 12885540928) (lf 2056381) (lf 2056381)) (node (lf 123709622509781) (lf 1130537656284774412) (lf 123709622509781) (lf 123709622509781)) (node (lf 1144050111280365750) (lf 8781713103371979554824) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 1351843) (lf 123156241842206) (lf 1351843) (lf 1351843)) (node (lf 680003) (lf 1144000075715428380) (lf 680003) (lf 680003)) (node (lf 15101305049) (lf 747687708499165220) (lf 15101305049) (lf 15101305049)) (node (lf 3449251) (lf 7305649325995941199894) (lf 3449251) (lf 3449251)))) (node (node (node (lf 7231862348606289805445) (lf 3342663) (lf 8707755023276515573828) (lf 7231862348606289805445)) (node (lf 1062952877763625100) (lf 1008911876090257472) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 15772246155) (lf 819750794927980590) (lf 15772246155) (lf 15772246155)) (node (lf 1908967) (lf 140750642700356) (lf 1908967) (lf 1908967))) (node (node (lf 918828892453707914) (lf 3416479) (lf 9076861061328427384936) (lf 918828892453707914)) (node (lf 65424767508519) (lf 14362001438) (lf 65424767508519) (lf 65424767508519)) (node (lf 8929188018558074372242) (lf 1130493675550572552) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 130857723298000) (lf 140754334613612) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 1237141) (lf 16913031292) (lf 1237141) (lf 1237141)) (node (lf 8389140541) (lf 139651667968076) (lf 8389140541) (lf 8389140541)) (node (lf 1810635) (lf 118757658837006) (lf 1810635) (lf 1810635)) (node (lf 1007723) (lf 972886380558991372) (lf 1007723) (lf 1007723))) (node (node (lf 99517413499013) (lf 918841537910636588) (lf 99517413499013) (lf 99517413499013)) (node (lf 117111747322053) (lf 963865983540641822) (lf 117111747322053) (lf 117111747322053)) (node (lf 942147) (lf 1098968479434702884) (lf 942147) (lf 942147)) (node (lf 3326223) (lf 7305739405685070168100) (lf 3326223) (lf 3326223)))) (node (node (node (lf 10134610055) (lf 3359063) (lf 8707908145663846449220) (lf 10134610055)) (node (lf 131404458745999) (lf 963882476215304259) (lf 131404458745999) (lf 131404458745999)) (node (lf 130306155323589) (lf 7822338320538517733428) (lf 130306155323589) (lf 130306155323589)) (node (lf 68726792233005) (lf 140750777180230) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 11678113930) (lf 1335326) (lf 11678113930) (lf 11678113930)) (node (lf 7010591510958326464662) (lf 98967723868206) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 134704470204565) (lf 1130533257969762312) (lf 134704470204565) (lf 134704470204565)) (node (lf 8389566517) (lf 8707502788712033533960) (lf 8389566517) (lf 8389566517))) (node (node (lf 972878684649324680) (lf 864776894858919964) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 16980091037) (lf 783712100156686364) (lf 16980091037) (lf 16980091037)) (node (lf 15101304989) (lf 1130511268542185492) (lf 15101304989) (lf 15101304989)) (node (lf 2089087) (lf 7674584203072756809742) (lf 2089087) (lf 2089087))) (node (node (lf 127005875364007) (lf 918841538044854318) (lf 127005875364007) (lf 127005875364007)) (node (lf 127008023060679) (lf 1135012667535654942) (lf 127008023060679) (lf 127008023060679)) (node (lf 1876069) (lf 1130531060959739942) (lf 1876069) (lf 1876069)) (node (lf 3473695) (lf 8707800041680603316260) (lf 3473695) (lf 3473695)))))) (node (node (node (node (node (lf 548869) (lf 3227941) (lf 1044953871812460580) (lf 548869)) (node (lf 12416508041) (lf 1008901980485607470) (lf 12416508041) (lf 12416508041)) (node (lf 8486466154191170060422) (lf 1144026463994478622) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7852630117) (lf 1130537658029604902) (lf 7852630117) (lf 7852630117))) (node (node (lf 13356032135) (lf 3359067) (lf 1153055658179723332) (lf 13356032135)) (node (lf 1071961176664227982) (lf 116561319460942) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 130305886822541) (lf 9298167918430513791028) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104127639757) (lf 1044949473161969744) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 5570224147) (lf 11543273516) (lf 5570224147) (lf 5570224147)) (node (lf 9076653868811560468630) (lf 11677581358) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9003002017000365523092) (lf 1107970729612066824) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 134706483601589) (lf 9002839845076273135624) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1269907) (lf 954852741669879836) (lf 1269907) (lf 1269907)) (node (lf 4362592287) (lf 1134992876326076444) (lf 4362592287) (lf 4362592287)) (node (lf 14832738461) (lf 138003206012948) (lf 14832738461) (lf 14832738461)) (node (lf 141304358953199) (lf 972885281181564942) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 1597575) (lf 3244337) (lf 1044953871946678310) (lf 1597575)) (node (lf 11745468587) (lf 954870335466537012) (lf 11745468587) (lf 11745468587)) (node (lf 128106595147973) (lf 7379508371979579588652) (lf 128106595147973) (lf 128106595147973)) (node (lf 15369543845) (lf 1071957876786708536) (lf 15369543845) (lf 15369543845))) (node (node (lf 1138699) (lf 3309923) (lf 1153056757825585222) (lf 1138699)) (node (lf 1482805) (lf 1135030259721961539) (lf 1482805) (lf 1482805)) (node (lf 52232104501263) (lf 7896125303430559924288) (lf 52232104501263) (lf 52232104501263)) (node (lf 69826438291535) (lf 130856380489838) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 99516339626131) (lf 12885450816) (lf 99516339626131) (lf 99516339626131)) (node (lf 499763) (lf 105565330604086) (lf 499763) (lf 499763)) (node (lf 118211661586583) (lf 1130512367516958732) (lf 118211661586583) (lf 118211661586583)) (node (lf 7986667575) (lf 8560226073697495678984) (lf 7986667575) (lf 7986667575))) (node (node (lf 10551960982613777399822) (lf 107214463729694) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4362575929) (lf 819740899323330588) (lf 4362575929) (lf 4362575929)) (node (lf 17114587351) (lf 1130512368188047382) (lf 17114587351) (lf 17114587351)) (node (lf 17248821441) (lf 972867689397911572) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 4630814725) (lf 3506497) (lf 1098997068683182136) (lf 4630814725)) (node (lf 90673421238057828838834188) (lf 963877534855512118) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8560262142083443769540) (lf 900814488709169196) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15638257831) (lf 1130531062973005892) (lf 15638257831) (lf 15638257831))) (node (node (lf 9887797121270128132100) (lf 3482023) (lf 1071984269159415912) (lf 9887797121270128132100)) (node (lf 134702322458773) (lf 138548935098396) (lf 134702322458773) (lf 134702322458773)) (node (lf 123159329734856) (lf 127553751703656) (lf 123159329734856) (lf 123159329734856)) (node (lf 17248936173) (lf 1130538761970434152) (lf 17248936173) (lf 17248936173))) (node (node (lf 10256632915856606773254) (lf 14362001443) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1466539) (lf 139650862661696) (lf 1466539) (lf 1466539)) (node (lf 14564384969) (lf 1130485979371716622) (lf 14564384969) (lf 14564384969)) (node (lf 7986913385) (lf 1153056753664835592) (lf 7986913385) (lf 7986913385))) (node (node (lf 29140078338053) (lf 783720904101576748) (lf 29140078338053) (lf 29140078338053)) (node (lf 1613893) (lf 864785690750451742) (lf 1613893) (lf 1613893)) (node (lf 17248821465) (lf 1130512369127571492) (lf 17248821465) (lf 17248821465)) (node (lf 3211529) (lf 972878684648570902) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4764803079) (lf 3457357) (lf 8560226106682844512324) (lf 4764803079)) (node (lf 3154436111) (lf 918844286085726280) (lf 3154436111) (lf 3154436111)) (node (lf 44535388872717) (lf 7527172397661583638574) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315742795) (lf 138003206422598) (lf 7315742795) (lf 7315742795))) (node (node (lf 43432789794827) (lf 3359103) (lf 1153056760375722092) (lf 43432789794827)) (node (lf 93696104730989123407855654) (lf 98967589650476) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1531270608053633044) (lf 882790748243132424) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 16577896691) (lf 140753461534830) (lf 16577896691) (lf 16577896691))) (node (node (lf 1777815) (lf 89620666892316) (lf 1777815) (lf 1777815)) (node (lf 8389107757) (lf 17046683726) (lf 8389107757) (lf 8389107757)) (node (lf 2056415) (lf 1130534357884059662) (lf 2056415) (lf 2056415)) (node (lf 2072701) (lf 8707800028486463782924) (lf 2072701) (lf 2072701))) (node (node (lf 10847144912193109418018) (lf 963877534184423468) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 8412670172896167502018) (lf 1135006070465789982) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1876163) (lf 140754334023716) (lf 1876163) (lf 1876163)) (node (lf 3211543) (lf 7674728330355460833316) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 286731) (lf 3162407) (lf 1108004266595762212) (lf 286731)) (node (lf 15637880997) (lf 819754099167117364) (lf 15637880997) (lf 15637880997)) (node (lf 57729259987013) (lf 139646433083422) (lf 57729259987013) (lf 57729259987013)) (node (lf 7852564517) (lf 140754334040102) (lf 7852564517) (lf 7852564517))) (node (node (lf 1188989884648439812) (lf 3490139) (lf 9076734941847163109446) (lf 1188989884648439812)) (node (lf 20401618990) (lf 123158389325902) (lf 20401618990) (lf 20401618990)) (node (lf 8707854109071898132620) (lf 864791189248278582) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906676941) (lf 1071971070926241872) (lf 15906676941) (lf 15906676941))) (node (node (lf 7748434236364146507923) (lf 11677491246) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362543159) (lf 138550143057966) (lf 4362543159) (lf 4362543159)) (node (lf 65426781003799) (lf 140754333794312) (lf 65426781003799) (lf 65426781003799)) (node (lf 134705544077493) (lf 972885280778911752) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 10478020865789331144716) (lf 1134996726765027356) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 8523341879) (lf 7527046286976412385308) (lf 8523341879) (lf 8523341879)) (node (lf 6510338135) (lf 1071941933398343700) (lf 6510338135) (lf 6510338135)) (node (lf 9445881521099734106302) (lf 8707800029585975410702) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1335443) (lf 3375413) (lf 140751985229862) (lf 1335443)) (node (lf 15772016811) (lf 1135006073083625524) (lf 15772016811) (lf 15772016811)) (node (lf 128107668906183) (lf 7084369473998944649260) (lf 128107668906183) (lf 128107668906183)) (node (lf 7986815079) (lf 1107986673805738040) (lf 7986815079) (lf 7986815079))) (node (node (lf 9597722763) (lf 3211625) (lf 1098997070293794896) (lf 9597722763)) (node (lf 64325255864357) (lf 10469228572) (lf 64325255864357) (lf 64325255864357)) (node (lf 100949364644900102929465358) (lf 1135012667535769664) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13503516619794991923246) (lf 135254427000950) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 12147925125) (lf 13422362691) (lf 12147925125) (lf 12147925125)) (node (lf 516123) (lf 116560447045686) (lf 516123) (lf 516123)) (node (lf 135804116066455) (lf 138003205947404) (lf 135804116066455) (lf 135804116066455)) (node (lf 140204310421687) (lf 1044953869933412360) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1843393) (lf 109964249595934) (lf 1843393) (lf 1843393)) (node (lf 12953559225) (lf 7527136358968959959068) (lf 12953559225) (lf 12953559225)) (node (lf 193520556818512) (lf 1130531059885998102) (lf 193520556818512) (lf 193520556818512)) (node (lf 3195139) (lf 972891878654083092) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13221568645) (lf 3195205) (lf 9003074058645175894072) (lf 13221568645)) (node (lf 130304812884133) (lf 1144014371850010678) (lf 130304812884133) (lf 130304812884133)) (node (lf 8560262142083443769480) (lf 7822338316140471222316) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16577781959) (lf 1130534361507938372) (lf 16577781959) (lf 16577781959))) (node (node (lf 95118293049477) (lf 3424633) (lf 1099008065946943596) (lf 95118293049477)) (node (lf 9002839869819446395028) (lf 12080021534) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5704933395) (lf 1130480481410842632) (lf 5704933395) (lf 5704933395)) (node (lf 17248936145) (lf 1130534364192292972) (lf 17248936145) (lf 17248936145))) (node (node (lf 14429642899) (lf 15033172003) (lf 14429642899) (lf 14429642899)) (node (lf 2056363) (lf 138551887888456) (lf 2056363) (lf 2056363)) (node (lf 15101272265) (lf 828747553117241358) (lf 15101272265) (lf 15101272265)) (node (lf 206716105818216) (lf 7674584201973245181964) (lf 206716105818216) (lf 206716105818216))) (node (node (lf 10773348923200854310916) (lf 878300894926897196) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 46734412128261) (lf 963864884028997662) (lf 46734412128261) (lf 46734412128261)) (node (lf 876645) (lf 138003206144036) (lf 876645) (lf 876645)) (node (lf 3326217) (lf 1153035863883120662) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2617434119) (lf 3539279) (lf 9076734940747651481668) (lf 2617434119)) (node (lf 61026049777679) (lf 109964249645128) (lf 61026049777679) (lf 61026049777679)) (node (lf 12249124497688531386380) (lf 7379517383576880857140) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 15906726059) (lf 1130533262130511942) (lf 15906726059) (lf 15906726059))) (node (node (lf 9961448981879698046982) (lf 3506559) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 135802102669479) (lf 112161729380396) (lf 135802102669479) (lf 135802102669479)) (node (lf 117112149942421) (lf 936833943771676680) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577880243) (lf 140753864188020) (lf 16577880243) (lf 16577880243))) (node (node (lf 1515669) (lf 783712100156727324) (lf 1515669) (lf 1515669)) (node (lf 12953559197) (lf 123159664394326) (lf 12953559197) (lf 12953559197)) (node (lf 1728667) (lf 140754333843470) (lf 1728667) (lf 1728667)) (node (lf 141304224719085) (lf 1098997065730392076) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 12282355879) (lf 1135014320024813612) (lf 12282355879) (lf 12282355879)) (node (lf 8412670172895966150788) (lf 954863182198259742) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892547) (lf 891803996086911014) (lf 1892547) (lf 1892547)) (node (lf 3440925) (lf 8707755005684329529380) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1106053) (lf 3309863) (lf 972878685722312742) (lf 1106053)) (node (lf 127555698213028) (lf 864790088998453300) (lf 127555698213028) (lf 127555698213028)) (node (lf 57729259986953) (lf 1144052852273938462) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443580645) (lf 1130512370469748792) (lf 16443580645) (lf 16443580645))) (node (node (lf 145140366778372) (lf 3408225) (lf 1071975471858434118) (lf 145140366778372)) (node (lf 92487031301390908245950482) (lf 1135023665269669972) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 61028331806791) (lf 9298023804341949300790) (lf 61028331806791) (lf 61028331806791)) (node (lf 15906480301) (lf 1107999867945271376) (lf 15906480301) (lf 15906480301))) (node (node (lf 29139004465157) (lf 12080144436) (lf 29139004465157) (lf 29139004465157)) (node (lf 12416639157) (lf 109963242962996) (lf 12416639157) (lf 12416639157)) (node (lf 12617996332616565440534) (lf 738675560435449868) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 1103514964915290292) (lf 9076680864566774104072) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 10537312397) (lf 1144021518205829148) (lf 10537312397) (lf 10537312397)) (node (lf 12953575607) (lf 6715398554930970476572) (lf 12953575607) (lf 12953575607)) (node (lf 6376054863) (lf 140754333892628) (lf 6376054863) (lf 6376054863)) (node (lf 17249067261) (lf 1071975468100337678) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 1409359877) (lf 3359035) (lf 9002893914660080746552) (lf 1409359877)) (node (lf 3020251149) (lf 864791188510081078) (lf 3020251149) (lf 3020251149)) (node (lf 128107132035269) (lf 9371765739143089799212) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449927751) (lf 140754334187576) (lf 7449927751) (lf 7449927751))) (node (node (lf 13624270987) (lf 3244397) (lf 1153049061915164752) (lf 13624270987)) (node (lf 93091568025198314593337364) (lf 100066027552796) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 53331750412361) (lf 9372081002112122585152) (lf 53331750412361) (lf 53331750412361)) (node (lf 16040943791) (lf 17181925592) (lf 16040943791) (lf 16040943791))) (node (node (lf 117108525670533) (lf 13691805772) (lf 117108525670533) (lf 117108525670533)) (node (lf 1548467) (lf 139650191573046) (lf 1548467) (lf 1548467)) (node (lf 9076770979996205891734) (lf 1071941932861472780) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 140204310192311) (lf 8707908112678497615880) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 319523) (lf 116559171977246) (lf 319523) (lf 319523)) (node (lf 565315) (lf 9298023790048298139676) (lf 565315) (lf 565315)) (node (lf 15101321433) (lf 1107970730551590934) (lf 15101321433) (lf 15101321433)) (node (lf 3293443) (lf 9076861015148939018260) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11074183301) (lf 3162439) (lf 7674737355146901635140) (lf 11074183301)) (node (lf 1062944631225090188) (lf 105558351282211) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 99740291179273090748661770) (lf 9372080991117006307372) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1908841) (lf 1130538759554515012) (lf 1908841) (lf 1908841))) (node (node (lf 774704907278172292) (lf 3219847) (lf 1108019663248212084) (lf 774704907278172292)) (node (lf 31339772796951) (lf 13690830878) (lf 31339772796951) (lf 31339772796951)) (node (lf 16309215443) (lf 698140414741495816) (lf 16309215443) (lf 16309215443)) (node (lf 17248886993) (lf 1108015261108060268) (lf 17248886993) (lf 17248886993))) (node (node (lf 118209782145171) (lf 16912449571) (lf 118209782145171) (lf 118209782145171)) (node (lf 4362575925) (lf 117661435084876) (lf 4362575925) (lf 4362575925)) (node (lf 12765696389844098957338) (lf 1130512367651176462) (lf 12765696389844098957338) (lf 12765696389844098957338)) (node (lf 1024123) (lf 1153022669072302092) (lf 1024123) (lf 1024123))) (node (node (lf 15369347237) (lf 900827139401121836) (lf 15369347237) (lf 15369347237)) (node (lf 97926681079912863791333380) (lf 864786790262095902) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 843843) (lf 1130533259848810532) (lf 843843) (lf 843843)) (node (lf 3162383) (lf 7305658340891777351716) (lf 3162383) (lf 3162383)))) (node (node (node (lf 10134560903) (lf 3391829) (lf 1071975471724216388) (lf 10134560903)) (node (lf 105015105872015) (lf 1144024269602144328) (lf 105015105872015) (lf 105015105872015)) (node (lf 112713566560397) (lf 8265006135112823734324) (lf 112713566560397) (lf 112713566560397)) (node (lf 9224444023324234301610) (lf 1130537660177088582) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 95667109314694) (lf 10940022812) (lf 95667109314694) (lf 95667109314694)) (node (lf 105015642742935) (lf 123156845821996) (lf 105015642742935) (lf 105015642742935)) (node (lf 134704738771093) (lf 1044920334828765192) (lf 134704738771093) (lf 134704738771093)) (node (lf 8389566579) (lf 7231754255613330292744) (lf 8389566579) (lf 8389566579))) (node (node (lf 1777801) (lf 810737553593761820) (lf 1777801) (lf 1777801)) (node (lf 16980091061) (lf 139653010145376) (lf 16980091061) (lf 16980091061)) (node (lf 15101305045) (lf 747682760227078164) (lf 15101305045) (lf 15101305045)) (node (lf 9445872513900345000124) (lf 1153055654421626892) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 15503646887) (lf 819750793317302307) (lf 15503646887) (lf 15503646887)) (node (lf 98531217785703672605851654) (lf 105558351282206) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1990851) (lf 118758397141030) (lf 1990851) (lf 1990851)) (node (lf 3359007) (lf 1153030367264423972) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1597573) (lf 3391789) (lf 972886382303821862) (lf 1597573)) (node (lf 127555698196616) (lf 98961281540148) (lf 127555698196616) (lf 127555698196616)) (node (lf 57729796874249) (lf 7527055302971760164908) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906676933) (lf 1044936279022436408) (lf 15906676933) (lf 15906676933))) (node (node (lf 1122437) (lf 3514795) (lf 1153049061244076102) (lf 1122437)) (node (lf 12282388627) (lf 1135024764781297750) (lf 12282388627) (lf 12282388627)) (node (lf 61028197556295) (lf 9372080996614564446262) (lf 61028197556295) (lf 61028197556295)) (node (lf 139104127393965) (lf 127557845606504) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10182981059645083369476) (lf 12214362166) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12953526453) (lf 117659824472116) (lf 12953526453) (lf 12953526453)) (node (lf 135804250415303) (lf 828747552983023628) (lf 135804250415303) (lf 135804250415303)) (node (lf 8523800691) (lf 8560181037701221892104) (lf 8523800691) (lf 8523800691))) (node (node (lf 34636696838159) (lf 95668450738206) (lf 34636696838159) (lf 34636696838159)) (node (lf 17114325175) (lf 7895990175650529263644) (lf 17114325175) (lf 17114325175)) (node (lf 6375989279) (lf 1130504671606538262) (lf 6375989279) (lf 6375989279)) (node (lf 17249067201) (lf 1153052356020912142) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 2483134469) (lf 3350935) (lf 972891881070002232) (lf 2483134469)) (node (lf 7315234853) (lf 954863182198366262) (lf 7315234853) (lf 7315234853)) (node (lf 128106595131529) (lf 7896071249239915102252) (lf 128106595131529) (lf 128106595131529)) (node (lf 6912794663) (lf 1130517868833275972) (lf 6912794663) (lf 6912794663))) (node (node (lf 24740957888523) (lf 3244399) (lf 1153052360450097232) (lf 24740957888523)) (node (lf 134702591025301) (lf 10469621788) (lf 134702591025301) (lf 134702591025301)) (node (lf 123709085556937) (lf 9372081013107238862932) (lf 123709085556937) (lf 123709085556937)) (node (lf 140203773485231) (lf 1130534363923857512) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 30238650327059) (lf 14227767331) (lf 30238650327059) (lf 30238650327059)) (node (lf 1564851) (lf 116561118134336) (lf 1564851) (lf 1564851)) (node (lf 119311441764553) (lf 1107970729880502284) (lf 119311441764553) (lf 119311441764553)) (node (lf 1144050111280234678) (lf 9003074032256896827400) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 1368227) (lf 138549404860446) (lf 1368227) (lf 1368227)) (node (lf 1614019) (lf 9372080982320913285148) (lf 1614019) (lf 1614019)) (node (lf 15101305041) (lf 1130494776941264932) (lf 15101305041) (lf 15101305041)) (node (lf 3482023) (lf 7674584207470803320854) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1105927) (lf 3457353) (lf 8781541999571487998020) (lf 1105927)) (node (lf 1433647) (lf 1135012670153392192) (lf 1433647) (lf 1433647)) (node (lf 1053954476615417994) (lf 7822239238048180518958) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 15638241481) (lf 140754334285892) (lf 15638241481) (lf 15638241481))) (node (node (lf 7527046286980775231620) (lf 3441021) (lf 1153055660595642472) (lf 7527046286980775231620)) (node (lf 65424767508503) (lf 15033171998) (lf 65424767508503) (lf 65424767508503)) (node (lf 1744981) (lf 747682759421771784) (lf 1744981) (lf 1744981)) (node (lf 140753462198480) (lf 1099009161364930670) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 10134659209) (lf 17046683683) (lf 10134659209) (lf 10134659209)) (node (lf 4094074925) (lf 14227767374) (lf 4094074925) (lf 4094074925)) (node (lf 2056413) (lf 1044920335231418382) (lf 2056413) (lf 2056413)) (node (lf 2072827) (lf 8707754992490189996044) (lf 2072827) (lf 2072827))) (node (node (lf 125906229502117) (lf 94568939372588) (lf 125906229502117) (lf 125906229502117)) (node (lf 112713432342661) (lf 1008901980485435422) (lf 112713432342661) (lf 112713432342661)) (node (lf 106994141370981130044981282) (lf 1130537657895387172) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3178773) (lf 7674674287159932289060) (lf 3178773) (lf 3178773)))) (node (node (node (lf 11208351879) (lf 3408215) (lf 9076843027138708570180) (lf 11208351879)) (node (lf 855780147877691534) (lf 963882483530252364) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 114912724033677) (lf 7896125296833490157620) (lf 114912724033677) (lf 114912724033677)) (node (lf 13429720636300764741676) (lf 140750776918086) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 11678113926) (lf 548894) (lf 11678113926) (lf 11678113926)) (node (lf 9076653869361651925158) (lf 100067235512366) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9003002018649834406084) (lf 1071941932593037320) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7852433461) (lf 8707538817509052563464) (lf 7852433461) (lf 7852433461))) (node (node (lf 1269787) (lf 900827138327379996) (lf 1269787) (lf 1269787)) (node (lf 9298023808193998979228) (lf 819740897712521244) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 14832804045) (lf 891797948303196180) (lf 14832804045) (lf 14832804045)) (node (lf 14093884496544902529118) (lf 972867688995258382) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 8486322024707295297670) (lf 95668451000366) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 118210990497927) (lf 1144019866924613662) (lf 118210990497927) (lf 118210990497927)) (node (lf 7315726437) (lf 1062940781927301158) (lf 7315726437) (lf 7315726437)) (node (lf 3490079) (lf 8781587017975575740452) (lf 3490079) (lf 3490079)))))))
set_option maxRecDepth 524288 in
private def p38940 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x49fc40752899ffe1b2c802528784ce07a2942c63725071b2c7ff528184be040293fc8d50f8a025293ec85b24ea07a293dc05902f949e60bb8ff8a4ef005c013862309e60fb293ac893102d49ce32487450be61b0a938d1d5115949be13481e8a4db198c22745398562047a29bc5370ac614e2935c08722d549a62a0926789a214d2932c6e70c4617ea21ec62309e610f2451c3bf1145498e1719248a4c300e401a8f4ea4bf18ec28983f8a4bb22c492dc09324b3224c3e643058c9e01ec203430386060cfc1825257809248aa92ac069015200528e4c1b52391494e388829d0e2949260db9248a4a3204c3edc8c90fb5493e2908406a49b06dc0f4924ba3fa024a924c63300de07aa923c3c1080149160db810305b607ac921c14b102a490646087e885a7020420242cf85a60cdc167523f825a160c281523d8a3e1002615c35d06ae0d64615471b8abe15641cf87908e2b1c6c2f28714a477189c0f0523989de15d291bc0af01ad48d63738712a4671b9c3118712824f0efc31381e1024e04e401880cb07dd48c61ce82fca45f17e40184f55a45e42a2122c2451ea922ce41f88b2848b3dbc3a68f6a839f06d401f8245039d48be857874d207d48b609c82cca45702bc06d52298ec21d7c3d447438dce1c5a39fc73f0bda1d0a913c1bf244b19440ff522387324592910c3bf0aee15e41f7521f91e220f6199884b107920d64688834a43b1cf439d82fb0a65486e05780d8a43306240c280d8a42f134c3795215815e03e2909c1c1045200c2908c3f710ae0252907c06723d5483616e81eaa41700942fd52098c7e0fde1dc83f6a40f435c3a69048a40b0ee403983f8a4070a641a952018e9241128ffc1bf0c9a17ea8fec0ff0f89236e20a88daa3f70cec2ba51f984ce2c1a8fbd1f716461bec58e51f78dfa1bfc5b551f58122201640291f391ae1f1a413c8c9104d47c632c81e923df03fc45651e791aa208a46dc8db23ce02428f6d1d510e147ae1dc83f723d3024442bc85723cf23543e2519d804646728f2c41f082633b28f1c22704fd478627291df91be21e64688878887b0efc21e804f07d947762fd87630dda15d246dc3b9036e203c42b81eb0e4e0fe23ddc8db0f76476e44b85b0a3b30d6c1d448cf91be1d443dec7bd119d0f5e1db83d6a3af200c8eac8d510ad474e2b08573091547460da81ce8ed31d5c3b451cb8ec6472a8e7c3b70c0610641eb51cd8faa201a8e5c6e90ae947261568605008607428e3c70d0eed0386229846c81bb037400c80e0a38b15fc1ee848aa3871d842d387370f2147060c1839101da069a8dfc7090e0617ea3bfc7590e461dfa8dec3670cfa1db23d0c89d113e211a3bcc761073616943d087910c920dc42bd87790cd646d28ddc5a50ec21e848dcc39b0f25146628c91470ff546de2c28778a36b1d7c3bb87790dce18742fd51b380b20fa23d8c0150f621eba8d8c67108bd10260428408a35f16cc3c191ada1f22252204c3c10a5e193c20451ab87421e528d4c61907cd469e30281ce901b0f0440651a5873e1e3a8d1c51f080d13e627684f90ae946860c5919f8b5606c28cec02901f1466e1508352a33315fc247519785320bfa8cad03f21521d2c85851938782055420447958ec21e52201c3c1080546461df81bd00b600c28c7c4d10ae9463630f848307cd462e213917ca313235c3f048bb91aa22ea8c3cd671aca15d28c2c62700b60faa429c89310a5460e46b8804a3031b9c3a044038a4210ac201517f885a45f63229176901b148421584068f731ee440640bb831202ea8bdc0b701f145e61e08402a2ef0f0420251758ca60a028b5c3c122d5459e8b387f6a2e71a8c1425171895a45be3df87fca2db1b541da516b8ca610128b4c1bf03fd459e4748894826304940988030a2cb089c14251638afe14028b0c3c10811457e8a485b2a2bb0f043298408a2b706fc32981fea2b31344283515790a21f5646487d48fc723043f148b7919222da8aac6e70e21454e2bd837722a31d7c3bc514f91ae213a8a6c00b0002182433f83d7116e2324428514b912a21f6474887c90db1fb444b47bf8f7e21b240fc8dd103d452688188969107227c44151478f7a22028a2cbff03522e228a1c8531126202a8a0c36d224d20ce41988d10fdd1e3e3b0878ea27f213c46b88aea27b062407c476b8dfa0d8c3b548e79066234446f482f91ce23a4417513b844e0a0289cc2270d3a075c12a51378bc21cf289ac7c111c544ce05e8679224d44c6324873ca25f43e446c512da20644761b0911ca2570c1c144c347051144a60e081c306a5449e1138258a24b116c2ba512386720a02890c75f06f61a7c3bd511f8eae1daa88ec7570dfa1daa88dd1090751446642187ed91ba1fb288bc1d306e6094a418c84311ba20c288ac3c3078a15d2496c931125a00c2889c4cb0a31444608886f50a05443e0428404a21b0a64885c22706e60d4a0c9c181032544268818842a20f2d2c0768ad49147188c1f64849900603fe46a880e81fb03f401080fe8f871f0c42447ad8f5a228c2ef4821918e2082882c4d10a05440e46e88daa20301d407c50ff908243f647487f6a1f723bc3ffc89f0ffd43e647488e6a1ef02f412c50f586e60952879c8e711d221023e0c7c10fe543c60c0835b032543be0c18595070e0692876c459091143ae33b834d0ae9) (ReplayFast.packedGroup 6 0x102c00287e88fbb47f40464005800a1f741719003117e3fe250cc52b1431231604682430f9b1f34146889310512306042924e916b1914407c3c1118900160028ff88fd3443c7df40058fba06dc0328005200618f40f5880f11aa1f147fd928d011900160a4840b1ff6031432287dd00ca06dc2008fbf116a02047be826703ca203c40a88d511821f143f4800488030f04042852f080d00160a487dd00ca3fec06286450782102c04680050296142c20048bf9ff6031432283c1117e05223eecffb018a19141e0814908161f747ec4feb80de49127efc57f0a05101603d8404918b102c20248bf881648f245ac0c50292102c8be8ffa8fbb021c20243fb8b2646ba0ffc397060107b6133863f036e0ee425488b5117e2314464883f10b2204c3ee83fb03da051407a40c583fe031404c8f00916b12a429cc6650d5d03167fc817901890fb646b88b4818b3f7c7f58ff903fe017c1f6808300fe3efc29c80c5200507fe94b81fe8faf23543eb4fe7919222fa7d2c2430c1211ac94c4f4f80ce040c41b493fa3ce0a32489c10104be0a3247ac029020120de171851324864a720ffc1ff1ff11f960db92a083ff07fc7f547e18d5e206441f88c48f5f186441b4265848611ac06341ff83fe09941f6c08b042907fe7fc81ff00ce01c478081691f7d07fe0b38ffb1fbe3efc3f28fbf03fe0314132c1771e0103167be8ffb0c8e06fc7ef83b90292102c208928d1fce02341df86190f8e235c3d787d30fc209941f691a911ea01542308fa51e9e040c0549255018e031449f824302363ff4489868324ca0b3a0ffc16703fd20de27a88f48fef23a441b833283ff3fec7ef8fbf03fe1f96801853904163c0229cc2df0a2605247fd8411251a3f9c30c853911ea3e94081814b011a1f2e3f488c10f9514e62798749200107fe7fd820b1f7e3fec32381bf1fbe05242058f0108224a347f383bf0c3202343e387cd0f8a235c44988d50fc220a43f2826507da23d400c80551e9e14e416a81ff04be1fdc956828c8a733efc7d281031fbe3fec323814b0a164ac480082cf05622c4c0f780f684cb137c27a84f31f4a4004081853882933fec132814901023df403d8f01010e3f6402f80950f9a224c40b92790c724a220a4cffb0292099293cc1b7250d213e373873a82934a5c93c81488bb318dc25483f6829305240b38ff882933fac0a48ff900be3f7c7808fbf0bb23f6432383b9251a10ec2a3854d011e3f9c3e387cf11ae20fc427885d24be400c0b88fa52562400430684e307b14ac630b86e70e2e1c443a0829906ee0b220a4c1491fd54abe04991fd07e9176631f927e82933fe40b8814887eb0b6c94e414980be3efc1dc8f01251a024c3e7883f10ba1f1446a87e50f9a224c40b87c711ae1ebc7d28103255e0fe41fa81490bb218fc00a8fd901ce01fc7be52af80be2b540a28b29253a07d47ec45098782191421984048a0b14142ad850884cb099493c8f00a55b090c7fe52ab877e0fb2954c3f7254f03c43ed8858a54b15ac2b28530a54748c41ce834704fd4a860f4828f23cf479c407529f91aa1f9294dc2db03d5468e1df80552345025e0db8096a533199433f529782f23fe2948c19701b14a2e081814aa49f19141e0842f249d4a162f785f100614a0e1dc82e324be4a7493ad27510b5483642788d7200947ce1e0861500aa109c8d1c48707d5121624284770ae9286629285748ba70f04321842f234509967fd85d304c9215e42b80948df31bac1a9460785ea0be41a945d38fee3ff43048fe7077e174c32286f88ba7174c7f580670c0e190c8018ff9251a02443e7883f10ba4a62303cffd0c123f9c30390010bfa174c2e68ff900ce0efc946843b09e602441f691a90f9e007402a883f10ba0fe428585510af2123c22c92651431229646b88a50bbd40163e3808e9fff13f415f87169b9706dc03280978c7a483204ac0950002025a6e4c3b700760f62132cffb0fee099250cd299200523d61df928a91971b9c3b787108fef1b4480242659ff609941d38ff88e9f1fb43fc46f9884e1012356d1f3109d14460db863d05c607aa1d3c64504d70f04217840484cb3ff47fd8feb0772019c7fc928d01221f3c3e6883f1126217440b928505aa4a747ec82651fbe0bbc176900324be3efa132cffb252e019c7fd928d01221f3c41f885d0772059c7df925f0f9a224c40b928505aa4a747ec87c511aa1f9441488c50f8e235c3f087af109e229490783f90a1614448018ffb0c8e0b541dc8dcb1b9207bc80292830df240043a786e711961cec474877d0f0e1fdc41b8fff09521ab4132826b253e0e9c19981a7020a051a37cc3090dea1be40b88fa5059e040c948811f1432138c21d8fe68df31bfc15886f907b23e942ef8fe7253623d430c928b80b24a2a94fc6cb1ffe12a41488f7d048604040578f4ea5071994941529d836e18fc0f5528580ce4a3404887cd1126205c3e7883f118a21743e388d70f5e0ee40b38fbf24be400c9428fd9036e18fc0f583f903d2050c12f8267002a3df40538100a537137c27a83d91fcd4a6692f81671f7d4a5e31b9288a52b2374949c8970b5d4a460a38015014e039c0808f7ca50b191c0df81ff04be401494283b907f2142c39f877d0f0e3ffc947c6650d594a36019803b006e3e947f384f5077e1864945c43b07d949fe0db82db03d6)) (q (ReplayFast.packedGroup 6 0x19064a891bd1f8216a43c586411f4d1e2e8de8fc30c86224c373878b0cee1d041a382fc9f4f3e9c807900d1fd929ae58d8311167907b60bb81ec8f6717341eb43058fb61eca0f6cf7f1ff207b446e8163060a3f6c0b68fc100d23fb47f48f511f4e0ee424c80410152119c0818a6aa58314042b5848a860b3fe40f688dd060a4b02961c87510a10c161828175200e403c3a58fe091bb469c03d88dd1fd2106480341ed82ee07b47bf4a6b94d61ec443984ba83db05dc95981ed1ff24b065a584991fd94af605487b09fe3127424c8ff0a56b13f445152b380f645e20f6c1ed256305dc7bf4fdb80f623720f6c09903d93f0e7f083031fda3eee24c8fdb1f862cb20f6d2b5041605dc0f64951927212dc4a841eda56a2374027861907d64aac0b1821302da3eec0f6857f0c82140c2b586c5091d190632086e70e821cec35a839f1126070c17e4fbb9f823eec8078fa7201b3f6c41bc103106d3eee1818f4d1f463f5c7fa81030c7a4aca0f6c57f1ff23eec321900d0dce07b439d879d0b4a172a806cfe1059e4ac424c900b9f4e402c80652b19f463fc47f9849d20170ac458d4fbb9f820c0c7dd8f51201e3e9c7ed80a90c76040c95841ed8afe13b40f686430dce1d0439d839f05fa070c19b8299112648cc3418797236d07b67e092bd08ea3eec8058fdb03da40227ddc3031e9a3e8c7f88fd70152040c01e86391f754af624786d1257a16a495fcdcd1b9e15d295ec78f066a0e6c95bc19d03614ad67fc92b700f64ad295dc45b01754ae66e28dc70ae944ae1ce912aa56f3fe48bc92b582ee46f2959c0a9256300f47ddc06b25664ac47dd82e31fc94ace03592b11f870b6c16e8fc2a56306dc48f81eb0f6e205a956c46707ad4a861eb85cd07ed4a7689f925ea3df47bc92f5289a4be180c02288af229e0f62941c63107ed3df60358f7ca4cb18cc0f4525f8c061962928c64b080d487623391cea4133dec7bf8fdb0c7e099c40cc8192411480630f83eaa3e30e7417f4f818932125c7c051c781e249440f451bd9fda104c80351bb80da4a6c31f82671033217440c81e8a34f3fb42068fe8a1d71f8c00a4ffd8cca1f82474c653080d2376322840691b703943d848d78c7a236a46ac651243907b603581ec91a301949264127837a049a464c63323e1231e2ff8658915718dc7fe483780e620da454c76521d5229e1df9288913f01847be489d80ca49e2449c3bf24c922460399282911f0ee492f43f580e60fd2446c747240122260da91a6910f1d5c8de484b8ebe471a3bcc77923751dfe2cc877e81c312d407041a1830606820d3c183034d07360da81cc83a306d40e84195830206520c7c181031d06460c0819087a70edc1e943d5876e0f521edc3b707b506960c181a48347060c0d141e5836e07921fcc3b907f107a60db81e883cf06dc0f347858eb21e123c0c7590f011dae3ab876a8edb1d5c3b647838eb21e0a400c84b10011fd642587f49073227c41c4869913e227241fc89f10d11f3e41f87ce9057224c41547b791261eda42dc89310b5219e463886690bf231c42f461391a2184a416c8dd1059207646e881c90cb2374432483b91d220ea43ac8c910e90a5e46b82968f6b235c3da47d391ae1f4a22bc8d508ad206e46a881a8f5723543d546139156184a2efc8a90bbd218e45385de8aaf22442ab4861911a155a41dc8870aad20e64478556905b22242ab445790c2115a415c86308ad0cce41d8332903b20e41994297905a0a5a40dc82b052d089640e82248f6b206c11240158f6a00523d9c7b300291eae3d580148f6f1edc00a529b8c7e01cc24c83f6a52f192c92345d980da176294ac07325390c161e0830485a70f04169523b837a48ea90bc763242d073e30581cea41301cc90451b1878646c28dbc75f236d47062cf91c0a3670efc8d951b98ec246e2201c085080546361df918ca3530efc8d4480d810a2032087c187021d1bce3b186f28f1b1d843c647918ec21e423c9c7610f25117e1e1845e833b06140ce41e1837a07821f4c3bf07d10fbe1df83ee8cef1d9433b47778ebe1dda3bac75f0ee91dce3af8772880f0f0420342a583860a9226ec3c509b91dee3af877aa51b0da488f43eb877e0faa1f3c3bf07cd10063278400a3870e7c8e1515b810e456a8c2c3bf230944862c291209ef701b40398f7aa51311fc1f55287868e0d0417f527d8e4a2ada12ec4d10a61095e12b833904b910a62149176a49f155c199924f111d49c603d9176a4df192c8bb525588620f0428f8304a347187c8d1510d873a44323f9c7f30666493e44f883a903320fc40c52458f0e1cfa921c45b091d3fee3248ffaa3e306dc13491f0a47347bc32c4ff9a4723fe291ed2710cb148e60bb8004a44b11448bb51af8c9e48f28aec4e5221f225c43bc8dd10ed400e01d8092a003194417791808217042c2ba44fb89f648e21ecc3b707b107ae0db81ea9fff06dc319929a9ffb06dc2ec826f24f93fee3c3873a9fb3020c0df82fb2449232e30e88ca911706dc93748818a2a155c44088d111153efe21291769efb18cc93c4f018102458245fc6030c5a1962002c0051ff1139e273929510ed22ce37386231ffd1fa6043915c880b1f3c4598658800b001432b814982f2087a062c8b30f9d00167fd80c50c8a0f040a4840b000a101478040059ff6031432283c10292) (q (ReplayFast.packedGroup 6 0x147428d8574893f003486e92d91e82127c205841f082e107485d90a121a2420c02a847f247a46141f485fd0bc2188c80984df09ea203487280391f6e3f541598103237b4a9c0e848bb88c20f5a24fd29125b23d049628f9d00c2024c9628f9d093e4284871800d21ba18b43e29259117622c492f86592106173c2fe91bd247a127485d52c5893e428495ac08124294ac61379264a523127c850800d25b23d0401c803b2026420c313923d0db93efe7df90d0a47b108c2e851eb8cb2462e4588ed9a4b2025224fd2d91e82019c871800d21ba18b424f803300aa420c76ac6030d63497432c449fa5b23d0403390e3093e3e742ec885d0f9e024c00686b10db9222e30180f28d634b647a080390076404c84186270ba210d4868449f815e4b647a0806721c6003486e862d093e00ec01b90831f6e4a44230847f2176125c7de449f893e420c44590bb0d624342445d2d91e82019c871800d21ba18b48f546b1886a171423f84c6894b18b424b923c893f4b647a08067241a003486e860325b23d0403380bd21c618b476a8ed901261f148ea83f707f2127c252849701e510b630c84370ba1003687192d91e8200348508067085a4b142088f7521a2420c01a87af1f6e222c3e387c5230603fc1d29031040a404c11e81cd055a1ac2445d2d91e823dd440fc035011910b6871800d214218dc96c8f4100ce10b48418619103e40c4134881903d242ec40b843724b2174404880351ee9207e216908321c60034850863725b23d0403382052026207c01c92f52175207e30c84370ba23dd496c8f41202600e404887c7230608f496f81cd0c1e08248729051055a3edc359c0592569174602a88a6885b438c00690a10c6e4b647a080671daa3b6401d920f0122127c25284970f8e1f148a7918301fe47541d283f920620814809861125be03ce1ec83d7099611bc4338860801b4b647a0800d00c63f5446090d0801b438c96c8f4101e63edc01b808d0f8a03fc1d290310f8e460c00685d1210610b430892dd0d63082482845d18102462a079c00d25d642ec04092d91e821744079803b2316420a2e8d2d91e82106c95890d081e7438c00692eb2176020496c8f4101221f1c3e287c9229e03fc41383a5206217440798f748ba345f4213908325ee10b6102901281e7003404080af01e604021d2c639111503ce028800d04be0a341198197246d003687192d91e823e74006905101e603fc055820920610aa643a87c8851f052c285916081e7003482880f325b23d0403082478f8a0232079d2d91e8200e41079012801b4b647a0800d007600dc8418fb70f5e4342006d2ed1eea4b647a090e300c24c143e291d501e6003485040f3a58a1762055c6391139003e15792f8801b438c76c8ed504da4b647a092ed00c24c143e387c511761f24413842d0fae03cc078800f001a02ac8c1828d051e1ac41ac83a50b421e0447588ef103e20743ff8247055206940e882d70ba20a5a358c6b10baa1aca216d0e3093a4c0c21690baa5db4b647a090e304da018401a80a9260a1f143eb80f1093a12a498192ed21754c1696c808d1e814c0e96c8f4100c2438c25490a122fa021c04690310f8a18e407f889ca603496404652ff810a45f297ec46125f718441eb52eb8c8a4baa97cc60f03a14bde30892aca5eb125c90752f382660b32978c4590ced4bbe14c8300a5db10b485052a7a54e047a962d2d91e824b14208805521054bae21682d2a5d3109c1f552e78c6e4b96033803523d7125c8f552c5a5b23d04205841508224b128f4c06123d21762971c4130cb14b863e880c6a47b48f41fb513f87ae44fc32c52df807e08f48e852dd808a0ab40e852db80de0b6c0f552d982ee434296bc299073a0c0296ac5590a694b4e2f09176a5a30dcc89352cf82664412966c14f021d4b2e8c188af0cb14b2642a87b903a14b1e039863f11154b1685d90830c32229a961c34104b1142603d8508a57f01ec8be52b18f5e420a953c7e310113f5e3198fd68927102c212925f21051236246855d0925206631f807304d2125c40c4fc184f619348b448dd91ba3f0294ed29d1f75051e0818146a54722542d852a1872e0ed2438c04108ce21c2439c5b1105a225a438c4bb10e621c48a791d52541487603685d904da4a9a904c299059147be150921683db02940f651ed845e17ea07ac6c70b9503ce07a800901e53ef67de83f6a37b09b435744fd89fa0fba8abc26d160d403e9618fbaa01b182405480410486031c8ab83d6a01711948e74fff873e0d4a7f9c57b0ee53fc60378ffe9fc320ec3f54fdd8aee14027ebd1ef1ef93f0e33588929f7b47b425d4fbb808248727d3c60d07b13e8e0f5927507f13dfe30188c8860b0c140784951809e13b630c83ea83db05dc7bf81ed256613b40b18ff902ea082c4a88499241125467ee8fbd1fae0b6c1338b2925462c0a0f6cf7f256613b40f680491ff23fb424c806d200e18c41fb885923aa21d445684bb24be19642308fe90bfa0faa46ec513201d190605980d889db3fe4276817711b913b695881ed234601240b18ff902ee4acc8de861925560fac2bf847704163fe40bb91bd02ea3f840b684ed059e140c2b18641035e172c3658fe11fe229aa320d00b096e12645908fa305623fca276d1bd1fc213b495f86410b4a16ec3c583031f763fda3c5c643109d) (ReplayFast.packedGroup 6 0xe542d08782a673044499c521f8eb21c9414a921f0f0143463a890d10f0145ce0719172a6f71894310877aa027164c809537986fa4542473c70111cd11be229846ea6ef21e4274537583f648c29b9c72f0e6a4dc634886850bf54dbe1c493458b324d129b6c3890f014dae47290e4a6d30d8c380911e9fab166c1ca87231faa43929a4c37b26914d9e11383a105094d960e982c8a6c70a6416653618aca123a9afc61f25554d7641c88e2a6b71c7409e8302a6b3168481853578ad6123a9aac29511cd4d4e0f182e691cf0d8c473911ea6a320d43fd53498af64d229a7c62307d54d3687c8782a6971354087487b8fea21ea469c7c311a54d263d19334a68f440c88f53458e461e029a1c3690cf21db29a0c12b05994cfe0e982caa67b1344299533b8dfe1d4299cc6f505994cde03f8030a66b1a548a8533390d216b2998d16f095d4cbe1ca878121f6069a996c64f248d4cae8a8867908dd4ca605e867904b14c9e355878291cf239c15b532591d64c8e881876aa643154c272531f85a24c661a38254a61b0d0412a52f58e4a1bec2ce838f0f0244bc94652d98df6447a873c59d2061439637d928ca1bb44bc88f50d18f7a23b2850c3990509420e3958780a0630e3c809c7250f013f6e08d818e9fab44bc3c04fbd88de219c3f84883910623ba7dbc64f24e120fe41f88e29eeb117c2ba48e18cfa221c06188e110ce11ba7a0c05924013b6e27b8714904304f438e830084fb07bc13f4271810a45e20cdc61125bd051e2198fda8213018404640fba62e4b72006d0e70019029e31f81e8801b003496c8f41014e017c031806500ce3f5481890a10c9a4bd2053c0a7214200340cd80810c964c3498740a7a632404c96c8f4107e2029c019803b006e00d48418fb71eea189c07d8109255614740b9847f089d042627a90d081f74c64809819b001a4b6476d8ed7043a01fc0578627077e06f4018810902460784126824906a609f407d40a7a5b23d0486e84170336003498f87c501fe029c932903104f603f40cd40a7a5b23d0486e8417263e1f1499090d101fe066c00680a705aa051c81883f51f79051e03f8fc0814f4b647a090dd082e4c7c3e291d50c624c8486880ff07f20fdc94f87c70772066c00686a3252a40c403f80a7028e4392053c25f01c647040a0839102021ff405388210f6206e41385321a6423f5247ac07d11ea056a990c16721a14c7e96c80931e814c7601c91f50b154c6696c8f4126324284033849f21b94c660e2819b001a4b6404093191eea02bc10c931b84f603ea98cd0dd001a192c0cd8081101e4b647a08039038a162c10f821910163f0492c82ed0122018c7ea53179db2202a98ac0af01f54c4e31993118c0a1962987c08124dd4c368b0854721a13e9e2718fa69f47142c16a8fa2a617180432c48618c02024c92c88b125c5115603281b700761ec422a84af0f7e2182984c627086a1742983c0ef260b04fc3d8419ba1a205c40cd53038f8a4be607f889ea5231f3c04a48db8f8a4a7c07f87c7036e4b6c16d81030bae079446d8146a3630ab40e6419b9f6e439c0cd90dca313189c9484f9d8a4245820cdc19b20624b647a080371f3a01843ee8f7ca1cf4be400648058c1e0acc046880503a143960b88fb6a1770d4c828c6eb05493efe02a83e89f7b05e4828419ba5b23d047ce80612606066c7df90a1093e404c100905121a24b647a08061093e404c02d86270c62105c873846121ca4aac21a90bb09323ef2872c4f30e9a4392873d2d91e82461428e843509ea42ec7db8499006e483a7dfc19b001a19340438fbe8ee314b48b0458b8c0a4b7a28ec62700b60fba0cdc00d25b23d04841841d0076180c04887c724b2453c8c4918311620f641eb925f08c218c485090e70d9e42ec0cd8fbb1ee9066e006864d010e439c26f90830c064b647a0803b0cae4c14809820120a21d3486890e522ee003476d8ed722c2150c2908fd5236214743b8858b0e2a062c0cd82a71f6e040c08e5305801a1b3c04384df25b23d04841803b0c9a3b6c76b81d1054e1bfc87287150ee24c1422891610a3a46c605991b0a60b021c006864d22ed4c0e00690dd25f31b2c87352f5a2c2148486852e590860ea2871c8270519127e31884170072124e30286b088f717cc2f18716801b438c00690dd093e3dd423d849320264b16302862d25964b7a953c03500c20242249d0d1258a4964458847b093e3dd4871800d21ba18b496c8f4124be196495390830bfa180485d805b21ca4b9427990a109264aaa976c06507494b1623d92d9012a3d02958c521084a23a2953c47b21c6003486e862d0cb2497c2fe86012106439421a84f32523016c95544f181261f1c8c192de88f7003486e92a71faa11ec809860509e111ee96c8f41254e3f54031849f1eea102c00690dd083e42ec20b90a121a2107484180351db63b5c8c2847108f6147404691790f8a03fc94852a7801a437496c8f41083e42ec20b90a108064342278c49f1eea4b647a0803500c6023496c8f41001a437420e908321a2105c850841f2176102c24f8f75006a3b6c76b87c70f8a460c07f81d125224a9c278851d08e245dc2f085eb07d6006422f44f188f613c41f391b30c463edc15990e4a523003486e90e3010e020494852a7a5b23d0400690dd082e42842059178a52340c49588f9c8a3b)))) (q (q (ReplayFast.packedGroup 6 0x6d400e801f281a34c4323820922d218d469089df076e1aa43d686e50cc217ea354c6371a4a4bac4cc46359a3e345c0da801d003e0cec1a480590c32344c16485fb055a1b944e68c190f5a18d43548d3f0e5e30b2a06c62d0cb2102c20e84171a4234946968059256223a48ad8d131a2a142c16a940b80c64a2aa04c09f095d4fb6136828c983f4fa46ec860b1a6e00cc0e7880710161f5492c8853183e013c67f85730ad215842b7818902124f9e0809186983f34dc01985730ac21244726846b183e2f241eb93e7013e33fa9f3c5730ad215842b78411083610740638e711d1e3af407292eb230d278619d834d04b215cc0c385610312464424889e11c9a34dc235824315dd27862b085730312061c8c88491095e0cec1a6825900ae01340c48187232200cc0ec89e104864f9c67393ed1bd6501e134863900ca501614691e703d14fb60c48187232208041028e450c5a4fb49f8d18b118d4fb61a183490816105c20f8e391c7a39048ad88e90ca6203428f8300a7cf090c0c2846b0c123e9460f8b8f185222e4134885307ae0f6c08d8d7719aa081420e8d8893c301340c48187232200cc6908ccd0c12278468d82051a6218b49f349e1831209a431c806503d2205c92c81011333042468844af86760d3412c8187068606242578999037a07148c8803107822784a02824327e234dc6908d251a364fb414082691a6208443318ccd082227e2a02c3c10ac215cc248834d030a0d0c69a8ecd1c9239b4a0282811bfe09a44fe80c312e9501631b80410406081467d8eb90822019c76a49e186760d3412c89990312061c0de9404933312bc19d834d04b2061c1a181891332278414081bf00624fa448449e1a7d2061c0c493eb13c23b341348dff037e5016484803093c34fac0c48101030e0624a0181bf00620efc4f053e9a80a4fa469a4999895e0cec1a682590ae6061c1a18561031212441df8031037e0a049f9940327d650144cc8d34a80b08f41218dd4a807500c13682671c05500e2b985690ac215bc6a68269230d4fce0c48100a49b37ac1338d509333346c6888d1704ce08fc9f544af895e0cec1a6825927e615cc0c385610312266411f82431a2e06f48c8803109220f04692924d13be34a453c8499227a3442926c2430312061c11f8d17232215842b984911a360d341a1913d04fe344492682670cfa27f2926cd1b069a0cec1a1856104fe344413386cf22a2282a4e4c1890202097c926499986760d3412c93f3095e27242b08573092244f44cc5401870e0ea24efc9df08d2119469049df9a5211ac71e4999869a061c1a1818904fe4fac4f0803113be2664a0089da93c327844ee899b280303b46a8846b1a21272619d834d04b2061c0c483bf120a00c2257c187031234d42578031037a375411e833b069a096448244af86760d3412c93f31bfe34d43518189077e0f047248e6d008218fc03984af1baa08f430891d11392200a257cdff078239b4039863f077e39240208189095e3ae41088cfb082202443e289c981fe49e49fd44af9bfe0f0473680730c7e0efc724804119920d340bf81850686103c301940110a6216c1ec83d71f760fdc1fc84630996165c416886b095e038c133827f12ea030c4e4540180e618fc0c488171efa4fee0f492811ac54fce0c38189037e00c41df83c127e634d47248e6d00824fec6ea8203040a33ec75c841d27ff019c9fec6311da94fee11e8908a7ef1b3475c53f38ac215cc1df849107824fc411f860b13ba4fcc6908d25008e4fdc6988631081e4fe69658888a7ef15842b983bf092208fc4ee93f31a4211949fac6cd1a514fce1df846b08d238f41df86cf1cb54fc61e083bf27e2090c48453f19a42349468b8609040608146668d310076107403393ef8c621ac29f6cd371a6a17fc19d834d04b2061c1a181891a360a0413493eb047e345c0de9191006234841e08d2500e6103c46453eb830e06244e489c700614fa611f8d16a4b706240c391911a4218b40df93e700620f04692840f0406196466688b10076019c92d53e78312061c8c88d21009a333420e91ea909716041bb884aa7cb030c0ca53e383de4f8618e821ca7bf04cc9eec32302f94f6e341868f0bf54f661e283c10a653ef625a80c31f7a06529ebc61f0c3a13fa9ead11b0ed94f4e1c182e50752211641a8844a7a31d94338c6710ae94f3e0e081bf04fd4f3626083df08a14f2e268853f0a010b1e163939ca79308b414253c7877e0f0c24453c58d1a1a042fd53c38e0a1c2c2fd53c18b26404c8d685b0a77f17b42f08716a77b1a4c24853bb83de48c410e83470d960a02809c38f20254ee643685b0a76f21b42d953b5833a1acc24653b38cb60ff422353b18c461acc95593af81a206729d6c56b0aca14d29d5c1a72753459c2d853a78a824e42845c5930b2a2ffa793d0671e4e104484553a583de0a0a9d1c66d08bd4e861be8776a6f316249bc539f82560b3a9cec62503c10a1e18e81f504290a0e143834105054e6e8af88869f7b114c7de53998d2612229cbc4cb10754e560f78302a7271e749c5c6bd27154dfe39b937e98df0c441878c6ea72304b4280538f83de4a1e9438280a6770c4499d538d8f86155a9c5c3a10f254e2688190e499731bf437f8cb8a70f1364087538586e245429c1c55b0a694e0620088e905fd4dfe0aa8300a6fb) (q (ReplayFast.packedGroup 6 0x3a8a4efc41d0312019c318809124b204044e488b11bfe22fc13d8ecc9333002425781cd1c9200cc69a87d11d7210743018d63254e1f1c3e292591d46453c07f88b11f763df47458dff133219624ecc42b24dd266631786311dae39b428f842b11d11f4672487d1081610448be8e6c8fa339243e88dd513321f1407f89d913be39b45c782051bfd2e3e0c4863f113a4fea4efcea30ba60034102820f1bfe025c71149d980ce018c7368db111832304751499990a202447518db100ce230473647d18336202c92c89991d721f447368067082202424ccc19b1016496420e92a701224b146b180651d9a4fcc13d8dfe8fa3066c405885324b222d495392f71ac64bac74541cd9a6a00cc02d804f27d2375467d87d1039a3a8c4288db113323ae404a808d082e019473692b11bfd266601988511b6223046cc8e6c90a3018c04641cd9a6a1f1c8c191d1039a162c2fe860f054e3ae47688ea30ae60cec2b084f307ce1c5424786d7236d1f460278cfb00b6375498087c72306162c75c826588763a8a004c4af06760d3412c800904ca1f442b78561009e012c2808573092201344ef824310a211ac6278d85030a2e3c19d8349023630a40ba82c890a3013c72047d184ca002467946678152031a132c33b069a0964257800913be090c2b9856102ee09942478cef08d22bba22bc6cb1a150996004833b069a0964257826502ee33044ef8243006615cc0bf8561096226641e383b70c1211ac24889d91792171489e8c5119a216542d780a90dca2254063840b0fa21f54937885119d60f6c80587ab099e20ec33384a108ad26662578265001205dc4ef80331332339c0da8059039e10d49378ceb0772402c89e8cd1015238ca805c18900da03e46684e3399aa200c3d5810302ce335a4efc09f1999002613284af006600247198d250c96496c69885ff2016277c405917724b24c062058094a01700cc0c381892322402c3259177085634b2805cd21083a34a48059291a522215292dc26500121b2c6a04e33801209942578033227a34448a68d311c6610549fa4e3380664534698806701221f1c3e2918301fe38cc1028d1b0c7e49e2719cd170c16277e9f491d11a2d1aa60338189020209ec68d863f1391002613284af00660cec1a682590012277c35480671c6645346af93f304be09ec6fd863f03d227244088411230639140e7805b1ba1453603385ff082e4fba719c067006638cc8a68e4500b637440e793011015453620886e49c6717fc20b8631080a4a9a354c0330d52090c7348e330f8e2094146825f27e604246aa4e338bfe15cc0c385690ac215bc0c4914f2306073c95c91911c7211ac20e83d68d5315cc2b0864b22ee102c211842b092238cc89e86a8a01b39144f08dea8d53090c3548d509c671b9472049df8012090c25780331c6611a44ef8e8700b63fe42c588071016209c92c828d04be4fcc0848d589c6715cc2b0848f04860cec1a6825915dd278603286331391231698b858a801309942578033118a182c96f880b24b238cc6cc860b25be202c92c88070faa090c019900d081602340048061018e11a44f0500d8c164b7c4059259100e1f5412184f1254e0024063846913be35647308427261d38ce36682649b33019c0464c39818e00240464c2d9cca105474149e19ab24c3c73048c584ca090c257833b069a09642b981870ac20624462919103b2083c24889e1185930c60c28b8f0ac215bc08d8c4f0a9a1402616cc2906760d0c36583b518720c447194c1fa41a0f5a4f0c6cd13bd23163658de49173062498d46e588d6403231ac8b910a60f5a132c34d0c6a097c257833b04b2099401988c513c23334027804d1a424fa468b86090dc92786121828d104a0fb48c18fa5039e26664cc805b009e336a4cccce7009a3702462c5730ac234dc67f8243009e124472686a988d62bba132c34d068618d4140828504be12bc019826527d21aa430586e5a3a21ac6871880684cb0d341a1863505020a14257833b04b215cc0c38561031246442488189030e464412f803304ca1ac437288c51a4210444cc46e58312061c8c880910f92209c14682431a42182492d82051a611ac669b8e4d048611ac0ec81ef040230a4618830d1c4d09960c481872322002435880950f8e1f248a787d3104e1b9469b82651c991b9603180670dca0a341218d211a4a182432983d71a5a20344ef46e58cca34546d0824308d64532358c0670816266437286b11ce1266620586b11a491b96121828d104a0fb47d28e390d63194c16946a9806615cc2b485610ade4fa4358828d1052496404a808d0816019c3724635895e0cec1a6825913c24fa460f94090c6a336c35494071b791aa64f094090c6a336c19d834d04b212bc60f93e900660624358916913321f2441393ed0d5127362ca93aa9333025401985730ad215842b7840b011a019c03192b91b32055447446e585a64ae2358c62b0ca6191c6e28dd100ce17fc20b86b08d5304046a446358c6a0cec1a68259095e278460f866527d2182c0e78807116e19fc234882727da0a440c486a902023562354c18902020e8c0c281b10b9235b231ad40906760d3412c84af13c2307c9f485610ad215cc2b788a90066345c666860b23a2200c07f863525da346a31ac6651a2e182c01991d1100e22dc33f9183115e202c92c8803253e) (ReplayFast.packedGroup 6 0x100c00486c5006a09ac03280910f8a03fc1d283a71d4d09ae322826b1bed203e01a880f1be637ac6de88c58336450c97b480f806a019404887c70f8a460c07f83a51bb2066c726440381ee05240c381891a6233dc7438dfb283e019401a8467083602443e387c5229e03fc1eb85cd113a07a44628d5e81ef0524a08941d1a623af467b803501ee100c7198dfb00ca0e94408881723064964048840b22ea357c407899900b2015c722819b1ba138ce1e08187031206fc329803100b2015c7228dd10336202c92c880f227a357a407c80f254d100e07b8149283a061c0c48e33080646447e044038292507467b80f7282238cc8ba8d311abe3af46c48e45080645ac6fd4403876e02a40308035036e0e944088e9f0f62100c0818dac9c6710ac74f40f782925074a08834d068639a4a0a8149283a33dca088ebd1a620624a1081bf1c66391420893ef01ee357a719cd310012061c0c483bf0c3e464423e803100b2508c74f84351c65508e6c48dd100ce00d44028ec0a84350440a4941d1d7a18dc67b80671a6200d40c381891bf609a40f4881724b20244208941f9c8a464410c541d8da60022a0dcd1b1c0637bc9f78d4ca8330a049f95417806a00ec6905415a27a0a12a09c637241d47368e680c6909321240f454118d920022a07ce6508223902a04c039006a345a98bc40b082249bc734526180ae0b1a176c0ff113a357a0a4c00902921b241764f4199d6103c67342ed8012052433582ed08160d340c3833b069215bc0c49285077e187c8c882531e82333466d8cef047a00fc2c58413100e33ac67987d50c964c3c9288cd10a3e199c48284610bf60f9c35087030de53d060c4818705da4a148c881490816107c20b8d2924c23fe4730858b261e202c6ac925902110526176818703123d040a49191250b4a1420e841f1c794a16677841919cd05267a082ed0cae4a140a48cf2a50b107420f84171c7a3a0c69492611d1e3fe4730823d0b16201c405882724b20a341348df3256221446d44f4185da102c0049285262e107420b94091a5a345c6908d250072187c23e8f4107ce45d468984f31a2234ec0308804a8134ffc32b8fc0a7ff00d42b985690ac215bc95c8e391ce2399411e858b0c3e11f41f38807101613cc41392591cea0a34428874704be09a46d28e791fb237ba98bd31700114a161768009250a4c5a9c0c0c315c94a160c481872322002420e86d51cb545d61a68343031204048ba82d2a45f22fc2ec8d50a01b3a9c45f8e409f8345ac10c4e3389e60f9a462c25f27e50bb69428009031238cc9178035118a4034176863100ce127c9078ff9092e12646ec8d491392040413d8dbc85db195c2b985690ac215bc95c931d258a019403080631ce237bc6aa8da51f820bb410f52ed9c72127c6e0500d806a195c0c3818923224bb471c8e3d0c62483c97384991c9a354498d900ca5db00d49c093ff1cc1231694280091c6648bc0c38189118a3a0c9768dcd232239049c0d2911f754bb698e92c500ca01847538df711723572462c6570292195c7198009250a48bc46286e1006a061c0c4919125da3934316918b0cb2180472893811b42018c42887c501fe0e94a048deaa81b17cc3505409801206240c39191281239543a581791c21502628f88cb0a9a23a29c0c18706860d240b5852102b638449c0874b0a9a232c72a52eda31622fc92f862b0c5e4bb477148c5918a0f0401a8187031219ac363864b012a1f1c92c914f116237940de8621232250242fd8e5b1f76497c7d3862f1d261b9c74b5409830e06240de91910062015c6c18fbb1af548be69694090782503468b8605007202543e39259229e460c45881d12626346c0df940f0cb23484316862f084a34dc917851f24a1503e1538d170072181419d856107b222fc92f84df0dfe34dc315862f1a7619ac363922f236a1c52a06d4090782061c0c481bd0c4246440188d210066015c68980950f8e49648a788b11f4e22fc92f8d3b1a6e18bc319866b1a7e346c37391fea813061c0c48d25281e18c403391911a423b5601d8ed49c674a1400486c928125034719540f9a2e349424fc067093d503600493fb8daa4fea719c187031234b47538e65006a18b496280671b9a02448c892591c663902a04c0090d924a140c38189281234b4753862d258a37348c88e4124be22c492c92a701f23572a04c0090d9244f4215834d06760d0c1a482851606500c329916911d2203428f830104020c641298b3905162bb2942c009250a4c5e36a8d0aa50b4c5c67f862d250a339c666929d19dd4fee19d8185068617140d8817907694fd603988c8a7df02a490ec4a924394c5e92d8008a5db147c8b05285999a00240c381892509400628f9000a50b464466d92c519fe496e3638d0aa45f34fc6f0931d258a01940308ee31c1222e46b5500ba01619343248e08a0173b8c3288e029c6722c492f4d9980ce0fe26c2c66b23fd314673c8e7d119639d2539c187031229cc53a8030989f187c4ef4bc9830e06242fb922e93c3187c21a89df88fa0faa4ccc18703124a122efc7b90bbd110e2218ea2839b119c5774009801207343e8ccfb095f05dc75141cd801212bc0e68e491a6a00cc3e88eb9083a26644ef8e6d13c23b3445f8bc9115a194c07f92ed1bfd27869f9827b13c237fa5e4c62d253a3a2c1698b8f8856))) (q (ReplayFast.packedGroup 6 0xc24ffc343069a09fc24d814901ee349468d8d1104ce0f040c3818913fe243401849ff8ae61584027848b160a2c1c25980a31605126e0a4834d068644f413f849b1a36344424c91f889370d0c1a6913d04fe15cc24d833b0d52094c0a480f7001215844ff8a6d0916319c63c823d039931e66de8f7b1a9218fc24c80a904ce4aa2536c343069a09fc4ff81870312013c01880a513a629b411e8a65893235224ffc18703121034633804f006229943629403138e27fc11e8f8098cf37046a88deb047a12641338c2098632d2455d80c315d9299619d83490816104c9af8dd11d3e13cc27a823d1d82362416882b31395244e1a683432831126e89e849a905308f46e0449b869a00242b98561077e122c0a4834309351aa60a480f7001215cc1a68187068615840c481bd232201342458031051e44f424dc27f09361aa4a0186c5105237ec6a68deb082612640368870905318fc1338d51081a4a746af46a993fa280423384991aa1126e68d8d110932099c500428f8782349471c8467126d09ae0de804d006109063638e9a829344f46f98d2901ee0d340c3833b0686062413f8d5904ce24444868031009a094c7fc823d15c903de07b8149048209ac14780090da23a6a24ac63f241d0a3e24d8913051e052407b824104d6002424a84b3105229942338d250d521ab2532ce39092e1b147264829851e126c4898495096603dc0a4824104d600242b981870ad215842b7818923221b143568c31257239c411e8a651db220a2618c5730ad215842b7818900ce125c24c8dd9230e08f4080809104be1f32356c6ad1a49244e0c3818928124644a0b44958936090424a8d25082a03dc004814904d6483c31b941c892b052407b824104d60a3c2338913093638e420a84950011244e24d80f7051e0524120826b00120d340c3833b0312464412984610d8a06240c391910c2a15cc2b485610ade319c95c8e71047a299461888250cc630b48c183e725be13cc4894c678da206240c39191082a30c461cc23d1bc930c63318c46851f0a3c24d4c298646085224dc241029203dc633826a851f00240a480f7048209ac2b981870ad215842b78189051e105420d8d251c72464495c823d093629945ddc6c51ce129960c493ed051a4a046aa449b806a209441487d324b230e2147c0f702920904135828f09363492356c4971a6d126e03381870312126c68b9191282e348404887c70f92453c43a83d705b2173469b920f0d5312643548d108937019c004803901221f2443a82d928390a3e0a480f7048209ac0048035093623141478e39092b1b1424a428f851e126c19d834d038a094c57783bf06760d340e2825301ee0524120826b030e062435680310cc6274a489c60f1ce91ab619d834d038a094c1ef8aec893703dc0a4824104d600242b985690ac215bc35692b925ce126a356c28f006a03dc0048149048209ac48982051bde019404887c70f8a1f4c07f8667074a1ab2489c06701ee0a3c01a8149048209ac004809125ce1f1c3e986670d5b081436284e18ae60d342b483430ac215bc0c4828127cd12569738e4c85b3125c25d428f812a1f1407f87c7047a03dc0048149048209ac14782d925ce125424dc6c51bb11256973914f006a15cc0c385690ac215bc0c491910d8a39341eb85cd241e12648c389c9040a380a16cc23d1b8a1b1473883a5040a37ba147c0f702920904135806700ca37bc1028dc4811f00d4047426b8ae6061c0c28561031234c467b8e871cd200d420a83b900ce09ac147823d1ba206f48c8848b089639145dd8a6514d202fc01880571b1240148a787b102260f52147cd3119ee3a1c734826b00ce105401a8573030e06142b08189051e37440de91910916112c7228bbb188a29a4018805703ba362463c811b011e1ab41ea428f84d6019c20a803503124b9c04884f11d7a1f1c2e687d30cce357c4e4810104f637ea135c067082a00d40c3818908ce39148c88dd1047a024427887c90b9a209c90784991226357a120c14904d64bdc67b82411a6206240c391911ba208f41e081bf006201646c480331d3e4ac46d688510f8e460c8d894208483052407b92f71d0e507c75e8cf7198e34c40c48187078209ac0df80310066194c0bf8e450836119c4628dd100ae36246148241046e30c46d68063051e023c3e387c9229e21d410083d50976387c270849b092a0b6416b924e9863194c7ce8e9e851f018c081808f0f8a4a7c1474c29829209ac97b8d3119ee03dc7438e450836119c0c48187078206fc0188033118a3744a1180571b1215cc2b0848b188a30c40ec8c28a84706240c383c1037e0754018542182f2387a462c41b1189507e004814925ee3b263638ec8a823390420d8e82a5ef00248be842f0da23aca633c403001122d60aa817c88071b44685426b880622d420180090d8a09ac66f80f7199a100c1a6818706760d0c0c4828119fe09a46339191084e094c66d823d1839319e6778ccd0ae615842458ce708ce198c633426b880600241358d1b00ca504497b941701221f1407f83a5283b1b1469b52f7a82209ac68d8065030e06248c892f7281234dca0ac09123fa0e92a08c26b1a3603dc69481870312106c690919125ee50247198d3684d7100c45a826aa5ef100c3628008a2d737cc20d8dea9c6701943ee83a4874f3a3c20d8e4c84d7) (q (ReplayFast.packedGroup 6 0x23164968cfb006a2312496c1b71ac602f403a800884d7061c0c4826a836f02f40db8cfb125a1264736807b001124b64968dff01c612c42b98561017a123c1a6833b030a0d0c12c827f04ce2e6c63580c3184124b60db8cfb017a01e400441b7896215cc2b080bd091e0d3419d8185036e028c12c8087125a39b20dbc0bd036e331e25885730ac2123c20a841f083639b475c8e490c324ba4660c017001106de05480611bfe06dc6d88035254e23063e2826701dd06de6ff803500c214bc95387c70f8a453c8ea929b1cda230407f81eb05aa06da460c5cd0c6618f475c8ed70802109c9568e488a5f105420f8e6d11823ae20dbc7c523aa01840c3929b1cda02140ad852f001a025c0db45d784de18e424e91c6836f059471140ef836e1f5c07f81e903ca03bc2eb813f0f55319e2a78545248d31361338b04925b12644964c398b42069a539c08127e529c603f8100940b3a3c1d28df293ff38cc6f749fb86d21db24efd1c1133b43fc1d449758fb225be24e84991ce124fe24e8d36925b2afc57880c316a51f662b985690ac215bc6ac9187092e35523eac32107691b961d181b088af105497344399bfe36c47368e231d1618fc20a927e831b028c02f8ccd031a334403f84390dca33ec121845719be1ab467f46e5880610e2356c269127e0e9221cc0a3031a334466684390ccf097c07e443999a201fc67b821d19a201fc66f805f010233ac31f81e91026209c21c8cfb1022460c2c58cdb0c42005c33386a98466067a333ccd100fe337c02f808119d618fca024241a1d6047a0c6c0a3031a33ac0438cdf04ce0d0c071834d04fe333419d824104b233ec1218ae484830904051818d19d6021c66f82670686038c1a6827f0d8a1b4c67f8cef093a2c1a21cc24305190906051818d19d6021c10e817919e5067e19181e0831b028c67982410106335c0fa818d19de10e424c820515b22cb467b814508262d842a38b4a831b09040c6826d19fe33cc1dc8ccd0152028c00b834d06760d243338201033e189c4f08435255649dc12c84f5059a0782333c0a30106335c666805f19b6199c66a81730d9a087a333c03f047a06d408187ab1006162c8d88cf70412338a21ccccd19b608f419d834d04a633bc24c8af0831b063405181f10481067e1f88ce70d921b3467d8cf71e821b920c6c18d029233ba0c6c4b1014609040418cd719e60ee466680a91982017c2e2817119aa040c01e818d0f621f6407884a919fe1b3c685418d82fe06140dc81bb12de28144ce818d0b2a16bc0cf87f71129090667983f101c6028c0b380888293126458340f7806e05bc68940a381ee029400480f70146073419d834d0292094c0ea899903ae06f45e482410d1617ec1e0820d0422080c0e981850ad20d0c1a4856f02ee058c0b691630d5a0bf42998a7112fe26bc50d8a3914e6046c0a28d708293002407b80a3030e06240a481bd009a084401883c1039a061c0c4892d02ee1ab20a4c00901ee028c0e681870312052435489051212319a0a4c439008203dc120814908c2066c11e88070faa199c07b8177227a3572120c0f7013e0902356ce411d3e103c73242418012028c36984390312061c1208031001203dc05186ad0d921b544ba8203187224224bac34d030a0d0c14093f3280625d49f580c313f91ab60c48187048200c41e0800901ee028c0e6834d06760d0c11982530406277c3568e391bd61b241408e4d27e609a44148d5093bf1b241e08e691bf60d341a182811d7a4fcc1348d5f105312a450046ad87820d341a186c905024fcca0189f9081e37bc6aa8e711efa479c9f6443981ee05dc69642418012028c1a6833b030a0d0c0de81bf04a61b2436a828127e6500c9f5897113f6030c6a041cd8c3e013c21c89de829305dc6e640a38292028c1208008829303dc0a481bf14da061c0c481cd0416080c35683c118cd1ab63568e451ba239a42338041047a18448e8840d22860f5a356c5730ad215842b786ad10523eec94e88550c621ee42c592b8905338e46e086310b16181496546ad8826106471c41cd81ee05240df8a6d1a42082c10382031a62347c68b809f008e180c20c8187030a062401883c11a4a18c497188af229e460c1ec81d12392137c153813b1a25028e07b8149037e29b40c381851052081c10186ad0146345c6988d371a42347c0238605083222fc457914f23060f640e891c909be0a9c689804b0275028e07b8149037e29b4414820704061ab419d834d04a615cc2b0848b014631340e686a9051e10644ff41cd8ae603dc0a48561037e29b4245882906760d341018253040e1ab405181cd15e131367348dd11d7a391424b823d08ce3132051c1bf030e06241e086530062028c8bb46ad9a5238f47478e871c323fe4962840f1d06398492a874b1d2d073635681cd18f338e424b8e4c93ff08f42338dd11bb2403c16c482981ee082c0a446a9905234820a4d13d02910a3e2b985690ac215bc692823d2571052619d834d0d52094c0a480f7001227fc14794030d8a126c11e89c70b16202c4298c791f76493263cc90514d9271e6af82671bf5126e6de82671a910a3e4ff8343069a09fc24d833b0d52094c07b8185051e17c44e38971047a030c6e289fb0852474a147c149093603dc2b981870ac20624536848b051e319e04f803094db061c0c483bf009e) (ReplayFast.packedGroup 6 0x46140d8842501e906de04892a701ed050e23e918480ef120490c400980ee06dc7458265028639b403382471c9200246ea804700ee102c04980091baa01dc0db8e8b1d46110475c81431cda18c41238e490c22102c2024143836e3a2c5c780768013050c00b80530011050e03b81b71d16050c75c84411d45050e0db8e8b00ee050c132c44319f5050e03b81b71d16050c5c78e6c828718c41238e490076180c03b840b04ca050c953920f24b212a4458889d1d99050e05e8077048e019c3188e4900760edc20581b7199205fc6b18091241e028c3e387c524b201f403f80ff23aa22c46d88dff1b3222fc924850d0b2e050c22a426580ce091c724803b00ee102c0c281891a6a09946b180d9227a118403f83d701fa37fc426825f133109961238e4900ee102c0db8cc902fe019c01d8091241e1f1c3e284a70942453c8ea80f31b31091e0db8e8b00ee10d47514077836e3a2c13280170f9a39243e880771ac6020403a807d1cda33ec6d884171d723a8c21686190f5e49dc69a92ab1b1a3b44257803509be040c6ea860f056646f203bc8051bfe1f443e68e4904ca005c0db8e8b069a0cec1a1834901c6091c6d88077010a33ec73684171d723a8c21687af24ee363476884af1baa096c16882b304fe099c9f48c18895f1ebc216834d06760d241078259059a48ea123c7cd1c92099400b81b71d16091c2578cfb007200d46ea8d350c4e229a123c265013233ec0db8e8b0f9a39244248d35015220146ff826500be091a46dc0a9048f099c077c0ef048d20163e887cd1c92099402f81b71d16021c03c8e6d19f6105c75c8ea3085a1ebc93b8d351b1a3b4401a8205100a37523e8c2650fa2021c73683b9010636c403f8d63095e33ec3e68e4900be06dc74588491a6a00d495380a915aa24ac3e381f50f6204fc59447d1895e33ec3e68e4904ca06dc74587d11ac6020403e88491b6234d401a88da8fa337fc2578cfb0f9a3924132805f036e3a2c3e88db1010a39b431f88491a6a00d4953920f15aa1f14076899981fe07a23e8c7d11bfd24b601a92a7015203bc3e247d1895e33ec3e68e4904ca017c0db8e8b109234d401a92a701521f1488380ee8f9b09943e8807919f600ec03f8d63010e39b43e6805f036e3a2c04887c523aa1764766892d0c624fda496c2650fa2021c736807f1ac61f3403c8cfb0076017c04887c523aa17647669259116222760db8e8b0d9a497c75c47d18f9a099402f8dff095e33ec01d889d1cda18fc3e888db9bfe33ec7368ea300be05e49578e22913b37fc3e68265069a0d0c0408d6304fe099c58147d19b6201f46b1924b11391f362578cfb083a104401d8eb91cda1f346ea861104ca009c00b86671bfe37540428db10102358c02f834d0676095413387d11a6a02a496f80ef10051f461328017030a062406b47cd84ca02146d88027002e199c6ff80811ac6017c084820f1c45042613382db021247f40f2426580121f3475c81b71d16212472486030fa239b49378ecd04ca00cc0248cfb083a236c1eb84611189236e0db8e8b109239248a788af117d09963e68eb9036e3a2c3e88e6d24de3b3431683c1109239243018187030a06244cc80d70cce00c416982331bfe06f46b18dd500d609bc02382649093015423f92188fa31f3475c81b71d16231423f8e49081e06dc74588c508fe392423087cd1d721f44301803b10920f5a462c34d067606140c480d901ba014c12a48498076019c90647cd836e3a2c3e6917f1cda44f46b184a90d9a3b323e6c1b71d161f3467d917f1cda028c2168e4908222d2a3e6c34d067606140c482110146095402480d68ccf061c0c481bf010e00c2297c611008e10e68fa91d084cb21248e841b784ca06dc69a84b1069a0cec135c2550ae606142b0818901ba035c02a848884cb06dc69a84b10ae6061c2b0818900a609942978e6d04d637fc1a683430872358c24c827f23f110e603a8cfb04d637fc2978e6d0c7e017c21c80950f8a03fc33381e88a5f017c21c826b1bfe06dc69a8053096215cc0c28561031201ec0408cfb1ac614bc72484890076037c11982670f9a0242297c085010201ec67d805f1ac636c421c826b1bfe06dc69a80530a5e3ae4319927f1c46099c44f8813102e209c92c828d012208cc01b923b05763632297cdb11ac637fc1a683430692109c107827f1c460bf413382db18b510e61358dff0872017c4628cfb082a107c20d852f1cda3ae47248ea31b6202043d78d631b1a00dc107885111b6388a462c43900f639b420982111d7110e60db8d3500a606f40c38189232224b4018426b830e062421c88c519f601e41359191125b0f04724840d1cd9231621c81870312105420d8e6d1c92021c8c844398872017c03f8079010e358c67d8e6d0932081475c8631242110e60db8d350312014c25885610ae6061c132d191091248620dbc0bd036e358c5cd88c504ca24b467d81b71ac612c405e8c6b1d72002403281e3010201f4107843898d724b467d803500ca02443e3914f04ca06dc6b184b10ae6158405e848f030e062432b8fbb1c9246448c2851d010230862a6844e84cb24b467d8dd504ca3ae420f8c211bfe019498e4c21836e358c05e807f001123166ff807f014509966ea88c504ca39225cdc92d19f602f466342658c3212c42b98561017a123c1328cc107d5))))) (q (q (q (ReplayFast.packedGroup 6 0x14c7268dd90c064bec97180f388a603ca354c009092e22fc354805500a64bb2354d2190b9f12042438e3c8a1b06fc0048187030a06240008033000600ec01c803709c20a3c90e84af00fe00c41df92ed1af6094416380df1ca2120430084a51c790a3e2b981850ad215842b7818925720a3c71c44e1830a0624726828f1bb112be0c281891aa23524147c4870337094406f40f780ca005c01989c881e303c4032834d06860a0405580f70336005c0198091260613820cdc00900ee066a0cfd3030121066e07b8e710ae615a42b0856f1d1e46ec07e918681ef18cc0328009030a062413483a511921ab440988170b9e180c1198fe724b21abc048803301be12042438c791c7903c6055808b001206140c48def1c06019c24f8dbd0c420944029821d03c2037c15e84811c0a37cc30084a481570024051801700be02ac078807f01ee067c0cd8d1b1bde380c01a92e7012237cc92c88b1080a27846fb419b814603c403f80f7001202ac0cf828f00fa017c31984af282e00d401b8d251a2a066c69b8d1327ea49fc3008d1f116634ea257c0a300be02443e280ff24ca09a4051805f0c6601f46d98ea724fe129e0bc8e26851f028c02f8d311bf63af401a9414833f028c00b850d033e12bc734419f882e129a07bc0090cd6028c078807d00fe02ac02f80170d921b1c14787d11cfa03dc12f86bd0d52028c02f80ab01e201fc03e8e7d0bca067c6988d1b033618c493286e701fe34ec456930a833f028c078807f0156017c0458573030a158401a80910f92209c10c819f0916112c5a48abb01860a320cfc0a301e201fc0718017011600240cf8ad5230a2d2c5a8821d0b3e1a5c1ca81e1034e0c543ff8b2911de4d620cfc0a301e201fc055801701160024227821d0a9a147434b819e8fa3028c078807f004a009c04580090bf6188410c428f80121b24324828f1cd234946f78da51cc239e401a841f2496498a147c009033600d414784af1bf636b44488ec4851f18ac20b849f01221f1492c91d51162196492f8601051e36746d488d71b6d0a3e315888f1bc238247578e551dd649fc2798e2f057a4efa0cdcd311a2a346c69f8417112103de00486c7014603c403e807f0156017c73e819b006a34c468a8d1b082e18c493f80f71a3d066e051805f015603c403f807d00121b1c73e8017033612bc6fd8dad0c7e49fc123d4211d3d066e2f680090d8e19ac051805f0ad20d0c20b86310122496445886c30cb21e4430086e71ddd03c605580a300be00240cd82471cd2355469280a9094e4a9c3e287d7051e03c413687d11ce10a3e0518017051e1f4600486c71cf91f3688381f11605129e20f84a71cc10a3e6928d55001239c44b78e61051e129e205841d028638e2147c009254e496445888bf1c72278473242478012066c05580a300be005c14784170c621f3425380350122483c3e2925923aa22c43e98d5d048e1f646b289e1245d091e02f80831a8a223c6b586310012188401386a30cd61f448ff824725c51f4e05180830012126425487d11b521b246d947d18c62017c1fc850b0012009444787d1100a1f4c3648ea6900b078c80580091c7a3a3c74b866b11263a4c3a68e1905de491474d47d3802e00244f086c91c991f46318925e894f18c420b800902fe330c68880950f8e1f148a791d507ee0fe425084a7093234b469489e1282e222c69047cd882e028c02f80090f9a00d46888d1b115646ec69b86c91a511f36051841700be00242b985690ac215bc04887c501fe1f346a683a5230e1b1c6b647cd882e028c02f80910f8a03fc3188417241e12640048f7d28361b246f944f18c060f5a147c0091abe34c40518017095e4fbc7648ebc833702ac051805f0012502428680910f8e460c0cd8e69051e22246e2419b8146017ca0480090156143404887c523aa066c318920f09e2127c22a44f181160024364849f14ca00120cdc0a3011608640fc808300be502400480ab0a1a02443e291d50f8e460c0128dd11a62357c6d6819b09e24fbc4478e450c1e3af47628fc31d81143605180170a1a1aa620b84af895e1054743450d881639a4692841f083a398436493fe895f105c2088e9f13c2391222acd490bb23762221c4a9241d06de364800881df1cdc29d40ab8146022c04380ab0431031e2118c4e8157028c0408087010a017c0458009043a031c364829101de02ac6b28d5f1a9a3dfc6a840ab836e1f1492c80ff1162101444f80ab1d7910166fd8e03117e37aa148c423028503be004840b0286505c14880ef083a37ac6d0889f102e496442840ef8522505c6988dad1bf6271c07742919abe10746a840c78116028c043821d068602041a6827f010a017c06382911abe107c6ac42918522107c6d48d291be600d446d42919a6236b46fd89c7006a03be05480ee818f0204042808700be031c6988dad1abe37ec4e3892c818f017c0438085010209940639403160e0a446a68d651a2200d47194291836e12743e292f91c0509966ac8da91a5237cc0db803501522302063c025001219ac31080270c9617ec0408085010e017c0638d4d1a8a3444319803501221f1492c80ff1162498c32c8d6b048f18043738d68818f021c02f81b70f8e1f143e4914f0fa603fc4138f7d1a3600d40548fbb1bd6002431080170d5200240c285690ac2031c14884610746) (q (ReplayFast.packedGroup 6 0x14362800885db0bb40798009000a1b1400b80a300aa37ac6f784110066380c489863708863532176c0f3001200140db86d30d8a078c019801712260b1c6aa8d5910323592163c06503c602443e280ff23aa0e94502929b1ce106de00b80a300aa1b4c0cfc19f0822106c730419f9c72105471e416b874a07a431e8ee281f7184407d40f78c224b72079c0050156198c00240ab802e45f2002c08b001202ac002840b234603cc20b841d250a38e407b801700a63f0207bc077001103ce00280ab0012102c8d18e4508363a1c03b8e9f08363a1c2088e690076102c1a68343002e014498b8d891d7a45d46af828500c2023471987c51bf64a7c32988e922b6203428582d5251636b2002c0ab000a03cc722803b02d637ec0db8e69033e18fc032809101ee0bb43e2419f800a05ac6fd8065015603cc722803b011600240cf80911ba21f1c310825103c2453c10e82bb057a36247d38ec0836f00140b58dfb00ca02ac0798e45007600240c28189036e005c040819f1abe02446e887c70f8a09448a780ff01be49e423087b2836f0f0400280ab030e06240db8dd1048f06f40298030836f02ac0b580051bf601940798e450c2206dc0cf416b800a02ac0798e4502d60f0433380531ba218440dbc0511b1203ec123416b801206140c48e6902d63744128805301ad05ae03380f31c8a067c0288d890c22019c01d8009012203ec3e387c51c3e453c8c191d507b23e9c0e884df1d823a7c153861d0e2e1b9c762888f02d636b20cfc0f31c8a05fe308803b030a0624048852f0f8e08cc8a788bb01bd03ce00480f180aa031e2439218800b02ac0458009030a062407883c102fe031c019803b007200dc33385cf01e6037c20282510009031e0bf80f10156002416380c7033e06dc00483c10cce01543648e3c833f02ac07882c70782067c333805500a61f420cfc0ab01e205fc16380c70012061c0c4819f232210147fc8e8f1be618143ae419f9bd644f4032819f0121101630f923c833f500c20240c78012005c02f80870102067c06380911bd64c0c6a842c782fe03c40558009030a06241e384e1058e005c02f8081033e120436480df04660944048852f093610120cfc19f1be50b1e270817f00120b1c0dbc6c91be6019431981b71392067e0cf8d58858f138430183c7227a500c1638061012210163e2925901fe22c49328404858f3534163875d80ca2322270c0ab01e20f04333805102fe00248c584e11b0622fc3648d8e89c303c41e086670156014c8c581bf078e02543e3914f0f590b1e2b985690ac215bc89e918682ff03c4055817f058e005c02a805100a61d7427088b90fa2180c8c588bf24be37646c7862f01f63b8c7139291117e3e9c76f900120191f466e086051c9a18b48f544e180aa014c02883c1001213846e08d7b1aa2181403080910f8e49648c188b103a21964159862f0c5a394472a87d31c99138602a805300a2007494884e12316460c30183d909be002492f862f0f5a35cc6ca81d1054e1bfc6c9861d0e851eb692f862f117e460c30183d909be194c1e080091f4e1f5c0e882a70fa2002419d85611d5640343d68eae8faf37646f08ddd0fa719ac373861d23fd1f468c184df0c06194c1e08009067615840e880fb054e05e47138e2b1c5e1eb63358715119646d23aec09501560b1c029805100aa00740bf80f124b222c43ae87ad24b222c43e3914f078200246f584051aee19ac3258fa724be3814317861d1c121b9c2fd47ada4b222c4989475d9b8236f4286c603095f18cc32c42c782fe03c41e080ab0012061c0c48667058e1184243850d0eba02443e387c5229e03fc8e78dc11bd606f444f8031010212ba3aec1870312017c0328031037a36f2286c0f10782199c04581c504310b1e90c80aa82ff03c41e080ab011600240c28189006600ec01c80370cce03cc24391a301be10941288dcc81e737046bd862104a2078415d821c81e302ac045800901e203cc019803b007200dc0bf84b10a1a121c9768d7b0c4209440f082c7057639443a68e108a1b06140c480df04a237046b9861f23460fbc27a844e82ff022c00481850312173c06f8251000a37044f08dcc81e703cc0bf80090a1a019c04887c7229e1d7423084f10b9d1d7603380910f8e460c00481850312037c119825111121b247fc450d801201dc73040f382fe03cc3e3809100be1432079c0bd001215cc0c285690ac215bc0c4914f23061eb43ae91cf08c2037c1198251111203cc95c47ad8962022c0048573030a15a42b0856f0312187c24391a307de037c22784f30466094444492b91bba019c31888608ebb00240c2818925da1d6e12880d68a1b0624033806500c237bc98d8d5482ff014c0288055017a05fc270c7c7012905fe9769183229e002430183d909be03cc6bf8dc51f4e074473a82a70c3a025438b92590dce22c473c862f24bd03ce30183b702fe019c3188091241e1f1492c91d511620fe4079875b0eba33140da87ac892722248eb83f681e302ac07881bf0a1a1384738862d09261aa68c588be892700240c381891c720efc02a8031051e017c24944e1817a00240bf81850312019c318920f01221f1c3e29259229e460c8ea88b107f21aa466587d101e639342708487111208cc06f40f38b2e18c430192e301e60f5a3e8cccb0b2e18c405e817f00aa) (ReplayFast.packedGroup 6 0x3ec00440f7801203dc03c80a301f7012404640f7881600140018009030a06346758cf70c6203dc4248481011a339c06e805324be08cc66d88af2306031a07bccf719d618c40df840b0012061c0c28189089633bc1df861f00aa121c01883ef01be017c03f84f5046609446688cd519b612640218492800b000c0048005088a100a079c1770429031e023861123a1001600486c50da21b4c00180050146468c0798177018d03ce1058d0a800b002400b808d0009031e6758cef19fe339c66f840d103102360c2818901ae01de34b80d8800b000c04c818c800700241a6818706760d0c1a48189000a03cc063800301ee02340df86c500ee1b4c368819f077e1ebc018807f050a03ec102820904da0b241da8d4f0fb229aa046c009000a1b1400480f3018e000c00280f7021201dc134808c821337bc20884151bd627846f940f7a81e03dc616408d801203cc063800300ee0d341a18281011a03ee07e8b0712ea1f642548e60811b031c0018009000a03cc07b80770336023420889fe811b38cc6f540779ce2104420a8e4d1d1e27847534003818e102c079800500120d341a183c10c8a199c00180a300be0214040827f0d8a500c1769247160e01dc07d8ea706860d3413f80a300be0d241d2881724b2023417e8aff021212746d482db1c3104266a282db1a9d0236051805f041e502404640fba8062c1c03b890b121e0d0c1a4851f060e2bfc0b5881110261f6c07d85730ad215842b78d37230e36cc01a81b681f719140c286390fca0e8c63381b080ef37cc6a6849d1c05000e063840b000a000c02f917c80074ad400480050d8a0f040798667018e102c00491a3000a000c97f807680070024001803b033637ac71e8d510bae393203bc3c101e6199ca018343069a09fc063840b0012468c1a4807722d650441d391af060e03ec20d8d511b42395424e82e318b903ee6ac8da9021205e470c4077801203cc03b40c78012001436980c701e6001407d8265051e08146e28039080a39c41638e3902fe017c03092151aa90b1e0df8009030e06140c483bf090e00c406f805f00fe08cc0488d550f9209b4871428f818e099407d80f3001200140c281891bde019416381c504a20a3c10780df0076385423080910f8e1f148a780ff07aa0f5c04b84df0c1a3142163c265018e37bc0328009000a371401c80910f8a03fc24d426581f60b1c90a83c101e6199c132806500c23532132c3c101e6199c0c48187058e00c40de80fb000a00248f986c504c90b1e07d8005001247cc1e080f30cce06140c4805f010a0204362940304ca094410780df08c20b1c01d80910f8e1f148a780ff07ae173436881e91c190b1e6d08deb1c9a384431c927e84cb0b1c1328e3d140a00ec92542c7830a06246ec8e4d007214bc04882330f8e037c8a792fc84cb06140c482650466037c23082c7074a204c40b887524b212ec048849d00763542163cdbd1bd600e490692fa84cb1ab46de852f1bd503ee06380f30012001430a834d0686028c013826501f61154333808125d20b1c13f86c52806203c583893f1a21115607980c70146099402f8009000a349401a80910f8a03fc22a807f1bde126e1d28bba88ab0d341a18d550d8a39c44ba828522ad0b1e07980c70146099407d805f004e00240028615069a0d0c333808501024ba413f941701221f1c10782c71a36345468881091a3d0b1e1a4834305fa0b1c6f58d9d1a9a0edc23380a912662b5c9828b2a858f126c1638da108aa351224dce111a9e11562338c4c858f0d0c1a4830905b6042417e8d5108ce2caa132c05f004e39846948667010a020401a8df31b5209946ac81091c3103ee23080a3004e03cc0048005069a0d0c16380fb0cce020413f8b030d8a500a07dc0a300be031c00280fb00110b1e8e984610146017c06380050012109c07dcd25006a02443e287c901fe21d4362805f1ce20e9425d8def00fe25d2063c005018e03ec01a80090da23502063c00901e603ec01c803b058e031c6e042c7801203cc0c281890eb5066e01c803b030a062407b94171b8212040cd40fb81e6002407d8077080a03ec03383f101e600141638205092a02443e291d508aa126c3ec89750bb23a3a24dc06701221f1c8a78009030a062490784e10c6e08cc06f8461090e4bec726449580fe4852163c34d06860a0407e849507e2483c3ec8975058e37ca21bc027241503ee00480050d8a03ea0dbc0a9260d03ee0db8009000a03ec21b86370da23b9a21bc5730ad215842b7920f086e461c24c8e8f08823a9a21bc497095235642208d5c81f7019c04887c501fe028c03f80fb086e125c1d28df3088237da21bc06701221f14051807f092a01f407f8e031d4e10dc6d944958c6e18fc70141b780ce02443e280ff0146001400486c505da06dc03f807d140a110c07f8e031d4e36cc31f8437a5b6129a0dbc3f1014606dc3e687d916950bb600486d3000906de1f8941b2806029a07dc495241e18dc70140f7886e313a079c0170146014c02880550066001400480f305da10140db849b041203ec03385cf0c7a1d7404980f70f8a475422a475d9c9a47a46a8463d802e028c02880331b1e47a46a145cf9c4e47a46a740f7a3ea03da07dce391afe371407d8e1489c31f1c3e2918323aa0fdc2e6863723a2376224dc0172279110e24b9412880b))) (q (ReplayFast.packedGroup 6 0x378634a88d69ad3074c1b98323025635a26eed1190751376639384cb0857166c2154dd580ea01e413f4dd182a24dd26e6c7a50d2a4c341da4dc58f360ed26a0c71d027a35026e0c6a326f936f6472911e9b6f1c8c4264db386d2064a6d8c1b11a4b0dcc6924d3f872a168469f937c9b5b103c78d4d73872a35ca6d4c29905f935fe05e8d7e9a6b0da469a476991ca1da203bc07704a536960b182149b431c441654d9d8cba17ea6cac6430e79364e1b481930fea4daa6c7c59b072a14640a28d3e9b1b0e4c9a24d8985720d4a6c1c11102f935fe3e087e49a530da46944d73844e09fc89d80e30d4635cc61c4d7b873235de3cf83b49ae743ec9be48db8d22236a627c583189d35c6234876c9adb0d7488f4d6b81c64e926b4c2c90d2a0bb26b2c68325e1358e09982ce9abf074c12b4d5d8d2e095a6acd115236935560ec82c89aa307641674d4f825e0b226a6c693236d35262ce93269a8b2e6c4784d4382a60ffc29b4d418c7a34fe87d81a4904318f441081a49a77156c2b584909a430e246904d37a6fa45cc61c4d358eda44d43f24d318ab24d82697c33f059134b634b921a9a53440c3f683730c721f943b68347265134960958cc89a4323644728d1f894e2e6a68dc6570439332606a8cc89a2f0a741644d158dea2122689c4c70dbd34460e982169a171bd4683c54109a248fa681c1870536442a67dc36919f6064a67fc135275d33ee89a928c99ef1bd488f4cef8e220b32675c57f18a1339e1ee848c99c70dd49164cdfa1fe069a5efc385070e2f7a66dc373068e0ae41294cd7868e0ce41a68cc099ab076c052821e99a30a743794ccd86e6442c894829d0bf5332e2bf83dd125613fa664c5870339331e37a82d0989b1cd46264cc598ba005c0279161089d330e02a8450998344a48f6835297e30e1c1c18bf098f30a741a9425b84b60b42635c353225208ac2fd4c6980aa0fba62ec451088e01ec8b04c5187ba12224b7c3dd12dd313e09c819c8d831b042fd4c4d8e5e17ea616c20504ad306611592f097770e0c88d4b9b8f860ea25c7d28d02221bd42824a738a9a4e42532c6630db928161c381a6938f161c4e349ff86f2035412c49c98d7e4bc24e3c37901aa05bc0ce499983a60bb41644975845619da485c663121525be2a6850492a3051449fc59b034924b61b981d3263d24ae2b584889227076c2fd425b868e096a485c0a511d3074c10f48db86e6077c46bc22704a9232635b86bb0bf523062c393b490e3103443843fb8eb20fea23ec58508f9100e1cc84028baf01ac2eb48bb8c66231a45cc35d27a922ce1b28fbc9157019404944a588261292453c63125c5227e20c929c824f016409344bb8c4612ea307c58f222503c630780f0913b12c44ba488f873e4dfa143c099050d222e26893a688df12d423748618b0a4ef2426c5a1265d21261ba934090570dcc99f482780d649e240dc1bb10350a5e0dd82968f6b06e43da480f877620aa112c1b9044920161b293e48c7b168431e4519871e14623f2c3690329029e03980a68fb701147d347d9878246ba3ebc071111d14e6254863704da14e23e9d2070e8e1d2c82341b78c4206da0bfc62302fd199e1e086668fa316249d047cd887e25423e4c08711d11ece02d923a88fb1d7c23e847123f645423d7c39521fa43e42d0863d034a1c7409e85348f5b0ea488c93e4826f04dc0ce475d8b42236487e90f9034e1d6e136937c8c7b0e543c0463986d21fb4881819326724a322e7c37702661c34166452f83de48c228cc599210513f62d2839f0f2113862bc84c30b9512ee1f385872761129e2d090fd21f2069416f87808937164c2d844938b2a05149d490ee88ab1e7c8dc44458b1e16c2217cd2f1a5a15d2215c519034910161a0833504a90906054803d0481100e89183b487ab16c41d3d1ad0f0109f61ce827c85db0d1c19b81d304a90b1e1408285015e4cda159c35d25b10a3e1a083350d2e0962132c69f236d091e1d086bd0f1d06de029825103c1067e23a84830ae9066e30e8d84831b0194932417f80b213f20b5c43f257d04260c38189048d03ee28f873e81e30acc0e8409d802e45da002d23903d1000e0018005013a33ca055ce651c821034741409d81f60264051408d82c614d2002c1770012000c046840b000a1094673842f19ee180c1e0809d0cce00cc0c6805119aa014c66d80f11a0610ac0558cff0c5a22fc94488af09be460c0e882a70e2a1dbc37040ab8006496c004409d884a339c2178cf70816337c3198fd724be3344456808101fe02743258a7322c2097c29081e900de335a04ec0811225023604e8003031a00248d18005011a33dc9fd9284811b0634055808c813b000c0c680050012027467b92b5015633449fd8cef07820d341a1866719be09fc13386c519fe1274634409d800600240c691a319ce00140848603002e05ac45788bf0cb233fc31792510a3e341a002c009067606141a180050b8a05e48b681b0800b05dc001809d000a00240c691a319ce180c675863119de4b8c457810902d7460c028805319aa336c8e4817919c50426001818d011a0022002c005000605dc67b40f780e622aa078cfa705664b2204ec40b000a000c00480f7013a06346758cf719be01cc07888490d92339c7bf8cfe81e3000c04e8005031a0024078844a813b03ec04e80a281f7) (q (ReplayFast.packedGroup 6 0xd6c0ca5341a68241cc2089092a6a7070412a5351881e3c729a0c417083a416299fcb5d09722d42713ce272455494e3119252a59b13649665339a026315a99bc23f1ff14cbe0aa8da8a497492c5655329a55e1b72993c4b927822caa98fc6170c360b2a98ed28916754c6e30c92aaa62f0c7c3d4531395f62c441458b46a61b0e5c1cc915aa6174f0455b530786ee4f0c3bd53058b260f52981c5e528194bf62c38488a5f706143d492290b1215d297cc13d25514bde97b8acaa58b06f496252f7955e201456b52ed921a0a2c48252cd85364b32974caff12a22c2a973c70f0595485e3839216a5c70cfc90b4c6b86e631aa96ec87709c94b2626b872d0a694b160df8214a57f1fb440252b5a11242a420b8f24a5630dcc98f52af8c3e0f9a634c61f18d14ab61cf872f23750176097805ca55316549d481a499bf0e1c66f52a795ae030c5574fff8ec20a647ff529d8c461c4294dd25115a54a2e14d8123021d4a26582928585162bba940c1790a0149fe4a88b269a230c8c688502b84da099c81552798bda17843884da1837a070c6d0407580fa01d40be4c2983a630a26d0c5f90bd23682932c2b306ba446a92dd103110d4946565828b1599493e2ca838722cf16cc8b381a6a29b00d48a6524d87222732925c88715c149161878bc4a47f16541c393aa99df0b343738e1519dd48f643485b4a4770d641ae8af8a473163c28a47418bee17bc3a040238046005c09d52378bee179c38b522f899214ea916c581237e1dda8e9c3690fda440c3f2876d017a474a755c6ff1d55487690a819c85d70d4c175827e997b04b40ce4c878c4a1c4a642cc85197a321a642c6fd1909222e2c1888aa42318840f0520f8f6607843108488a41b006400b80f88e871d0c3c8520b854a0d4a903c32303b2027c10a51fb8dde0a92174c38d05d147e62c091509fb70d847ed4f7f829a3dfa664c379199104de2c18379019e04da8fac36121c53bbe1ce8eee990b1bec64251f3852a3aaa15bc357056d47b61ae876c85cb135c2ba426184c20b928eec64f23b927fe34b89fea1d7038c8754d41873a07bc1ca85a10a5e350417f426586f60992422c29507063b5c42282e69c8b00ac0128e44a3d30dec1a951e783ae095a755c3611d563b7a806c36d2019475e9198502997b1bfc65e51d38cf2095a8e7c6eb0e251fce1c582950fe505460a88300a38f1cdc93451bd866e0962775c6f109b20a9264ac39906da3baa63bc7250d8131c664a8c77061e31c264ac311061a32528ddc2a105fd46de0f7839d1ae50ad614a82b4a36307bc812c39d227539361c48e4c89b7136c3794fb1852a3ec27e7c17504313ec618593d29e9f3cb47d89025218642447a78fcea35f1d8c1518352a35b00a400d80d89a6f43f487c8d36a31f0d5c89e51878cc61b6a8bacedf226a4da28b6c36922d945ce0ea809f043d45b647588f122d73b045cd5163837a06fc10b4eab82363aaa8abc1d501a6095a8a1c04901b144f61c4913386220ea2891c6930ee5444e42090f92689438e39290e2a21702940be5107877e0f0c7498860a1ff0ce424a4f41842e3d0410e50eb827a1c74351912aa1c70e3c18682950306168431e884d243e23b40718221106a4d4c13f50838dce1cf2807c399201b0c941da500b864a35da802c39720030c641da4fd78c8a17ea7e1c66307ba15342284fc18dce4efc39e4fbd83de44aa7ddc39d03de0c647dd87ff11de18f49be871d0d464a1a7ddc319072a168461c81a501c604f47c0cf8104f93e9e140831d1f030d1c2974ec186d23b027bfc29f0a5d3dee071827c9e8301349ce4f1b892a449a777d0fd21f220841a38d369dd7089c76688eb0ff234da773d11d225e4d12771c61b04ad339e2608ce69dbf0d8408d819291cf046c4734ed990863b5e1c183a89d9b0da43f691031d9934de1ca8d3692a30e344a84ed18bc21c4a766c7e522661db2764d32526b13b163f681929d831fb4881819305624a32174c1450b360ba49a881a49d7b185c3894eb987320ed2755c833056d36f63f287f51b791da61b487690fc93a9e015801d01b13816029805105911b0670288408d7f1afc3604ea38c0a074274bc021002e036a749c02d003e035a6a7c1d91a9d129e1c784a70fd53a3e2d0839503493a2e1bb870d0b021dea61cc395187112462bf84910ad6141a743c3fd089d39e630d8617059d39d61c4859d075243cc8184e7185020a0c11691009cdb1a8c07182829cd314fc2688e6587ba458a730c6510e81395604182829c9b35143c14e49838206fc1404495850a12541404e4581f24f3a71cc075242938ce0f982829c5f134429f857f07ba13fa6e0d0f91b821d641c6818321fa43e461c82e101c61fdc110828485c30e3c2d0863d05c20692715c16d043931e63b18c789c4f014402982ce9c4715fc8c74cff8b0e0dd467f4e1f8dce44dc3884883910614526aac4d90ae904d61ba81351aa9386688192d8904316841ca90fd21f2208270ac2c90c4a0b322aac86510ee11b42aa84e49c230a6467149138272338c167829d12251e1647787849c1b085c10f807922d138262c286930ef5381687c863c9aa304bc6a84e03814a198c10e4dff8c8e45a26fdc055246d37de884928c9be7193c39e4def8ca21cf26f5c299111d35de1cd8d768ed31fd43b44d658d6a35926f2c1d3273d) (ReplayFast.packedGroup 6 0x36e26fec6cb1c6d36e633189f89b2b1d943b181bd0782346c710861b1fad346e07b8d1a9a8f13cc3884a759cce390c754864b18b5291e20e900285b703dc10e865d05b51cae72f84111a1d0b6e0de834b068a0bf407b821d0c3607943b2876318b617ec10e85670ada0f0429d834b068a0bf433182db148e1cac6848e7b0822395a395c7610e560b741718d9e948f33846f884111bd91cae5298723148d0b6e2b3856d078214ec1a5834505fa1d8451c8a7514ee1cac7188e0b05b636e2448ccf51cce104472141e58ec61d846ca40f78406083407b840b03ca058c4488fb71a8d369e72184191d09351e6a3834b068a0bf42b387610ada3606299873e9a8f102c92a8d471b02462240cc8191c2d36061a5834505fa1d842a0873e9a8f51641a5834505fa351c2078da31bda384c3b1875f0ec21d3439e873f1ca6178428587111fd613dc6be4d47a8b20d2c1a282fd0ec61d7c3b08e171be2369c6a3850b1fd636043a6873d1cee17846dac4f70e21351e3b0873e91230794106817703cd20663a68e768a1b38dc3a58ef48863130c91486da83d307a420984191c7507a6731840f1c7d079e7678e1c83cb08440b4c1771d4103de1088203041a079c07b80ff1c4237f40b487650ec201bc96d82db074a18ac0f288191d7d079e07b91d501fe08341018765068a1d841a5816305fa143431981e703d236aa0f3cf7d0c6622446cf8d4724e636e416e929503ce369c1348431261e36d2939c76124aa369c03980a70c6a0e9412f850b24e636d2448c6330eca1d840f4c06f25b6498c0f483a51c5238c412f945a8a1b080c0bb8df8839b1d2c70e40f7915a08341018211039a37f42868e6b01ee22440b4cea102d236ba761c7650ec606f462d85fb1c8e18943ed8ec281ef0844101820d115a07346fe850d1cd618fc0398ec728ba07a440b885b0c6a142c07b864928c103de6fe834f068a0a0475f80f701fa3582a30c7630ec21ceaa2ec2111d8e080c6fe87650ec2097c1348ebf28b719243614c5b8eca1d8c0de83bf0c4e17ea286c2110a1a3b1c92a8ea08a1b0844101820d078238843b28763068a0d2c0de871d05fe14342fd86250e923b0a40cc25f0d8514366fe82dd069e0d1432582811d7e09a40528c5a839b1d942b883510ace157c0de81cd0782143431391dd10311436a2d8de90a1a384aa2dc3c10eca15c43b183510ace157c0de945b23ba17ec325945d28bf1d2c72b545d917e1d2c772545b8c421894a2b86330e9a381aa2bc8c728ab1d3476941cd837a0734a2a945728b318c43198df0a8af231c92f8e4b0d8e397aa2ac7650ec606f41df86270bf6192440cc8191c3a38c421e87471c5920663a688191d9f1d2c7584819887a1d2c77641cd839a385c73988bf0e9a38ec73b843d1ccd073631881cd1c52231c3a68ecf1dc22064727843d1d51206630188a71d221b5477441cd8c6222fc32c85fd0bfe18040e68ded1c96206472f86d51c7d07363b28763068a1d841a583bf0bf61954a2a807310320e9440b885b0c6a142c39f82fd02d23a940e68e84a8ab381c21e8df8a8a739ac723841119f1514630186011ca5513e8c484bf0a3901ae11f91d0800b01ac1338004a89b130c06e86cf0b8a3dcaa25c23f1ea151263119104a88f1034232860907ee00041eb40058c6600123c2c5a10726470435587ff0f0950b61c4942ca88b21a42d85443861e3b5aa20c23f08714ff601d93fca40b481484e543f86920d0c17e4fa59f4a4272a1ec2ad055e3ee2902cf35082241ea7d2d07b081a42ca31ac63f2409010623580410c6a3e92a1dc23f018d35166a2936ca87315dc27f54378ad6157427f54358b464cf2a19c5630b950e9e2c983a6a86315fc27f51058aee14f4882425b86e6074c12d542f9b661d3c0d2542d86ba126c98288971142440c3e1942b9ada1d241d452f385320c5c97948cf919e35b2a14c357283d509e1b887a51a99509639190b0a8470e843c754218c8a491aa0fc5b50f4244f2a0ec68725e1506e1ca9344a8330d5c899541781da4cc2a0ac36103254c661c9930494e7160c5394f7f86b64c626a8c31d1efd35261918d50939308bc4e444db87263522078c04301e10a8e15184da9c930d34001867906760962163ce49058d487e1c7921ea7770e749dd5413871e31629fdc35b27f546be0c391ae8ebb0e143ae534d8b264d342d844078a42101aa08c389070a0e0c630540f9e1e1064797502b85961acc1644f83a0563e0c1348f96a81b0d9c88f540986ca0652a02c33506014c661b29318a7ff310c9e08c2ea7f737740ca52cd82464b329fbd0f9202530562c985950b1e30522a8c4250aa14fd631183eea7e7164c2ca8ae2a26b44d444353ef868e18e287bc6390fca0d1c87b51d9870e47621eac595072a0f529f6c88715d54ba69748acc880f021420353eb8042005c06b53e98ca617ea9f3c5030a021c3c02a83ea98d3121c63453e5846219da9ead34126a33c3c9a88f2ea7a7178420353cf8ad6157428153bd86ca064a9dac3770ef54ec699988ee874f0e9c2d9534da69a22529d7c59326d94e9e19f833505954d4e0de9352a74316243bd531986d23102627c375189d077606c81dd2632381299fcad127822b8a90bc29d242d4c9e9d09327267d4e865a893c116514e7620e90648f5b0d943d653918d2a3a2a9bfc0bd26d7)))) (q (q (ReplayFast.packedGroup 6 0x3dc19e834b028600d4205841528a646247508e89008313cc27a82cd112100d603282050286019c3b2876300820efc31391ff1d7e073442c885d10ea1f3c0498035006e34cc6c58ea1261213d4744851d08c20b620e6c14300ca08140208c5b0ca23b1c3b28763077e189c8ff8ebf03ee07cc3158d990bb21f5c2858d6111ea36ba020c065040a050c0338e470076024c03387c523aa0734763863b0fae0fdc6d7808305223afc2ec84971ac23a2476586d51d76182402092151a650a463b287610c9a1b0c13d8d6109323a243678eca839b1d943b187610ca205cc39e850b03de366431b86c31d7d06de23086a0828701940a18c5b0ca206dc3a6874b1d62351c77641b780ca050c62d8651040207347184143882e18c403380650402050c76a8e12831b00ec92e41438286105c03393fc8287105c31888571b32142c03284170286368ca2f87630ec2194417d87448287142c3b187610fae050c72b41738ec61d840a1c6510e75019607b82db1b2a019467081431bda10740c6945924be22bc8a780651b2a03dc67081431bda107416d82bd02e6381a0c6cdf9057a381c0b087471c1505863b1876102c105ce3ed8df902e635e20a1c06505b636540a18df10ace0efc0de86270abe1d942b8835123ba382c15e87471c0d050e07b806519c20b6c6ca8df90c4e06346fa84350ba2050c68e914d1c01063615e8e070c02105c07dd18b114d023e3b187611be5019604788ad01fe03dc16d80651b2a0af468287471a1233d407d82d505e2492466c40fb8ec61d8407d913119da4b1c680408f81ee0b6c0328d950c661d942b883510ace157c3af8761037a023c67483bf0c4e0af468286010e8e19646848cf51a1e47748f28cf10b864c5c448408f81ee01946ca8633011e341467a87630ec21d1c684925f081e33b40b0c64f0a3e1cea047c2bd05b5019616d82bd1b2a058407f88ad031a105c45582db1b2a058440b925901fe22b40c68417057a216c31a850b00ca023c45d8d950ae2159c2af856d08620a4475281b7085d10c662d83f11b2a0b6c1078761062a3b3c39f86010e8e1954453800d0d923a62148c8910522229c3008d3d036e3b4a148ce8d036e34aa0c6c16101fe22b440b92591b2a18cc16d87630ebe06341488431190e189c1df81bd095e18047564291852210c60328a471c850aee301841d1b910a463b1875f190e0aec1488e6685770aec2058423117639ba15dc627069e0cf42af856d2312174428182591a3506360b080ff115a205c92c8d950c660b6c10781bd057a06341df805b0c4e316c15d84af112210d44f0831f230a10c463786491b950aee03285ff0c020aec73b8ed3083e023c21291a31a7912be257841f0cb112be3b2857106a2159c2af8e631d2a47743a38e98831b0b6c15e816101fe22b46ca9451031a12bc20f841d1c7d063616d82bd02c2205c92c8065031a36520f5c4610c420944350418d948e1d7c3b08e3b1ca61d1c72f8e570b8603ec18c87a882c301946ca82db041e0584205841f083a105c0c682bd1b22076418f81eb1c760e946be41eb80ca07ac7be83a514e907ae8c2863300ca07ac16a87630ec227842188c6f2262372e73b87471cf536467be83a514ea224471d8d7d98de393a448c8910f6529d67488e63261e356a448c05b069e0cf444842bb8bfe18047698e95052239da0c6c3a514e9058616d87630ebe321c0328d95057622ac4589259148e019416d8d95057622c492c83a5031a097c6c892631b46058404880371af9364672787650ec2516c72b48aba8a212ba15ec7630ebe321a15dc0651b2a18cc16d83a51bfa372c15e82bb1dc236443008037018b196406288aa9b9701941d28627077e18cc0f582d50eca15c41a885670abe1d840de8dcb1dca477473980950f8a475431a850b0e7d372e03283a50ec61d7c3a38dca9d9f189c3b2875f057a074c7698d3d090e1a826fecd9505b618cc03281eb18b619246fe80950c661d8c3af87c524b2475445886350cb21c9c3008c871dd937f662d86490c961d8c3af8e7b0e8e39dc643c2bd190d372e6438ee09b2b0b6c10781791d41346e15d87b299170ecc9144c758c9639aa637c765069e0d143b0864b261e09fc3614a5386461eca448d30913c2096216dc0f7043a197416d461b98de322c1868c7485bb172474242db837a186c6f48d1b1b2a0b6c07b87650ec6316c2fd82dd1c7600ec448841b1cc61b5c74048918ec61d844488df11cf6372c40b925911550b7616e803b0822294c6fe834b068a0bfc3b0866314ee38863928a389bfb382c31f88d11dea09a43658ee494a71d8c3b088918e76055439e42dd8ec61d846f6863f05ba395c39d873d0a16148c16a8891252a49d46cc42dd9bda18fc1a2834b0e3a372c16e82ff102e216c3b08a5300ce1c8c72f83f9082a1b5c71f4d1b9a36365416d80f7037a33e430d865d18b633a41e38de919da33843b287630ec217ec6fe8d091c422244716c5230e75388631f80730ec61d8439d8fa30e7937f6670834506961c7416e82ff1bfa198c51c4dfd99da103467886d71a1d37a63b2876307823f5a6dcc74d1d59351e31387630ebe351a0e6c75f0e8e073471684f324f136566ca8e1318b6346c32e8e209b2b03dc10e80f719ca365470b8411037a186c32e8de90eca0d3c3b183450bf637f41408e2904d2) (q (ReplayFast.packedGroup 6 0x11042f3871108721bec86c85c9215d110649884410a9212ba220c95504b710e4300825b088224c41df88970fda440c3f289fb017a19e4260848c84b7096c27a88970b9b1fb488187e508d627ea27ac4390c01110621c85b504b624c41df889709ea173212dc4390862255412d87e50fda225c2da425b817a110421c89310ece179c1e185f7077e096c31d8a79238a1c442ea8a868c7710e42188955088202f412d83bf12620da42c885b3112e440c4fd92d90cf212342e6c5cd14f5096e21c843112aa180406180bd112e1fb48818db3251a27ec3b581110dea19e4484825b123111062208439086225543f287ed112e18062d985d98b2a16444da4441887210c44aa84410daa24c405e84c1126e24f42c885b3112a225c87e85d9273624222ecd1030ed6246449e92d11222470448045cd8a9a1732220c3bf087210c44aa89310bb211042da9081112e440c946874d02f240e22ecc3bf20f510c62ec85c90b7e10c22ecc3bf20e238fc71e86348bab1bec8364439926218ec33f83690c02175425884391c321b222eac5d50c02176436487c50a9e2a523e2c54d0bb11b262ec85470ece179c2fb84df0e22225c2ec83bf0df6421c2e386c88c0317643e285d5112e151c30047c58f8a176425883bf0fda440c3f289fb017a19e424690e50fb518ee49885d90b8612c43e7863b08721f5c44b910313f60efc3f687e5017a19e424687db8a9a29ea3ebc5b10c02164429f8a868c77176425885490c7629ea21cca95150215fc21c47cf926213d43e2c8970cfe17642a386c992aa180630085b08cff153c2ecc67f0bb11ab61c483a88cff17dc3b385e7095e1c44258863b077e251449b86fb0b86421c7298e510c6917662ec89548c7715e421c46358b76170488a45d989620efc2ec85b1112e1fb488185cd0baa1f9494689fb017a19e424686218df629ea2ecc4b1077e0f04224858d0bb218062c8858f151917660b193d88bab0da43f691031ae21f922e6c7ed22062e3c6d945c388ce119469a44f58fda440c6d984e3251912be1df83c50aee12bc28084f18dea044467d44af877e0f14a1c443987860efc9e3848b0cf210d605e8d3488630efc72d8e5f0b7244521edc4e307b510be0248cc287f3182ca2043f7904e175433f43d780c60f5a1ecc067007210e21ebc03901250d4638692f285e3090c35642ef8a024d3c28142db8c0a229a16cc04707b10af61b4911b13f507362e38c8a836f126424b8d66818b18cc062418d893a355a0b9c7471d32058474241438c9a1b0a036c06d093221c207bc06d09324a0a04ac7630ec201c632882ef0e7901968f28cf1082e398a020ce431cce1034742403580ca01c4205926b00e200d4032820501ee33b4735841f083a398c73380411c7501c60b98065040a00d404a8e6b0286398c038818d0d5239ca0c6c6cf1d0102560de806503d618943298173028601c41008205036e073404a8065040a08040388143037a07ac31281730ca606dc1e0803b1b5e018c04887c7229e3b0c6c581711d41025604380951b3e018c0c688bf1c52276470e40958e9a025492c88b1117e3b844ec8eac836f06dc0e6ce891c361d3474a41b7901a3a846dc8e1c82e705cc01a8065040208140de8e3b1c26391c0f58625036d05ce01a8065040208140de862718b607ac3288e17039a39aa0a1c03500ca080410281bd02e618940f58e171cd6050c71d8c5b0ca207363a58e7a828706f403281730c4a07ac01a81cd1cde081473580710eca1d7c0a1846108ce1a841288d268287180c01d8142839b01941028035037a05cc31281eb096203dc3b285710ec6157c33c81cd0912112c71d846514d247fc36e41cd80e2019401a81bd02e618940f582051cd6316c31593f082e701c4032820501ee06f40b981cd057a194c0f58c5b0bfa0b648f58e471b5e00ec2328063183d0b6604386531f3a12c4329808724490af60e6867902e601c401a80650402081470b82d91cd507360e6817300e2019410082bd0c42389416cd18b28ad0af60e6803500ca08040de881903d71d943b183c127d1073601a8065040a1d943b181bd1cd63aec1e0865303d505ce038803500ca080410287650ec606f43158c5b02e607347358ebb078207ae31085fa839b01941028201006a01c43158c5b037a05cc3b287630c5a073431085fb078239cc3638e80839b5154712417382e6384c72381b78e9a394a0b9c5cd007611940a1d29107ad01c601a80650402081407b87650ec606f467c8ce519da0f0432985fb0c4a1d34682403581ee00d467a814300ca081407b803519f218c40e68ce9036e33c4038885b1162231c67e86d51a1d01c607b803500e2059c66c40718286019410280f7006a33e431880710fae0fe4684850b02e506de032820501ee00d467c8603028618c4453889f115e22b4667914f23aa07ac6808291288e06dc3108cfc852319343b2876109321b0c13d8cd2836f18c43b2875f2506511c0008cfd036e13c20f5c065040a03dc01a8cf90c06229c45691d5115e453c318889f199e050c3b2875f092e1294a23800119fa07ac27841b784a206da0e6c065040a03dc01a8cf90402339462d86510e963422020c06504020cf41a584350081050e032820501ee00d467c83f104020cf41a5840b081e47946748cf119ea01060209188806b0fc40328201040a) (ReplayFast.packedGroup 6 0x22843f687c321e206544028111017a289c52389090d2a357a523c797148e273c18894011335291e1bd88750d2a47e491b4a27915623ec1ad9443015627bc52589e114620c44a00889093c30dcc14c831726c927761d1919e93b3099488349d7a1fa22544a24985a3862a3453f897f8b2225ae25a85b281df0f041e28aa11496169c0aa80ee928b17642d84919930a02ac54848f586d60c846bb4891912225aa463c6fd06c6457c88f48bd8d264de245dc6bd274922de6d282fc8e831e7c1cd84550f1e169c3a048ab925222ac4ae8371201522ae1928d7706de02ac47d45bd92ba02ac2de489f830a161c88a48918156270243dcd2f076921d61bd86950ee921c61bd93348faf4de43e88695246e21c409687d6895f1614257487186fa162400f802d01b605c40ce485d9dbe21ec274485b825a332242cc5e70bee1c4c38b88578b0221563d286952709209e35e828490331e944254813a21250023aac8d30ea91f861c487e0901b0df40ce480986264a82403c37705991f861ab911322791f6e14a830d0e4e0ba23ebc3bf078a1f3e2c085008f8b0bb441547b9a232064a364c6fb0dfa289a332c4b5273518d64bf8a690186275a306c3892609173609e871d0a6d16f60d488fa888f225c881936887eb111c33183f4895f0f0c1df9398890315ec2d287990b950fd61fa8447808624c221cd12f05650fd61e083bf098a111a1edc5a30a650b761cc91e280d7182c035404385ba0f041df8481008612bc10583f5203a3e9483284af0d961b4421c9075092e19941ed45398af6168c2e543f58902103402183f521560efc25783c10c190fd6240804305ba0efc257820b081a4084109853904221734a1d880301fe0fd40b18fcc8a7340d4206903e808714e416e80430422404424085bd00e614e40218635077e41ec869943b100603fc1d286cd21a916f629c82dd0086082c81745398dae010e31a848105ba0efc3dc804320e63e4c86286090d921b3c86386370cca12a4136853907b616f445e90270796460c101806b200d1b2686680438f7218d424083bf081e3e1c83a86c9077e120420782dd0c621ee47c3863520ea17fc3e28fe90f9e010c80e8207206a201c8e487d680870b741df88271022460c8e880430faf05b47d547cf8902103c1df82dd0f723e1c31a90750f8a08fc7f447c58c62080c80e882710261b267f385390d9241da3dcc027005a03e2364c6cf20f516f6862866507b61abc81388bd04060fb42de929887b718dc1ed467f9ee2144c7a546358da61b5486683bf0902103c83d448187820efc82c82dd0c6a407c1059093083242241018fed0c22011c00f802d0cfe162c444806b1eba08cc240467f87820b741df90590c6a407c103903b04063fb4105909310121f8c40388b7083242243088047213a1b3c36a816302da425c84a8fcb1f5a08fc94c82ad02060f2408f463587820b7431a8175207518d631a830907823fb40f1821707820efc82c8611008e427436586d1212e4254134823f0d6201aa240c0db0902425231ac3c1077e416416e8211212610648448633041a40ec2f785f702c605b47e58fad1fe23fac409850b1fce1d2c84e909b0d9e1b5439d9097212a1df4134928e8c1b1b447d245cd87820efc8d38ff88b7b401c11f90c48b6f08f47b644af895e419420790a8895f104c2069072887342b4206907685bb0efc1e08439268212bc16e44f5a47a238a257c6d7240910e616e84af0dae10e2257c3bf0782481221cc3c1077e4d42218c15d0a650b761e083bf05ba3c3c78e840d1e490b761e083bf05ba105420d905885bb0f041df90650822422212dc6bd1382470450540ab84b6019c020c43107820f0c1e28041095e171c2db85bd081a39f4740857480830f041df8041087213d4055404187820efc02084b105b910e61e083c3077e0f1431a8fa50b7e16e42ba443187820f0c1df83c5086212c421c8fa50b8216ec02080ab0ae910e61df85c70b6e16f472f8e5b22290f6e03982690fc20e92033c25b00ce25540e7c4b71279019e0338439039e2552178c41d1b59073e1df85b5112e1fb488185cd1b661f9494689fb007a02f43068679091a0f6c42a87b9039e3fe437e8a1d03a6090c4ee40678872096c1e083bf0cfe419482b907102ee3c34033841720ce1b2c368906b20d225542da88970fda1f9405e82f10486406c61689088cff096c1e083bf0cfe4164364905b083e05dc78546c987820efc33f905920c610e412d81770d963c2c368905f0d9202f43f287ed112e255425b87c48d930efc1e0905d1eb212342348243280e277461690188cff10e412d83bf082a19fc36481771e311b2612d84390cfe104c20a83bf0d9205dc78846c984b610e433f8415077e1b2c36881771e2a125c36480bd0fca1fb444b8a8f0f8b16c42ca89b48d930efc789848d1dee11a453c467f882610541e083bf1f4a3c3c839820b203a01cc31f86cb0da241dc83a849704d23ff41d2463ba88a211a21cc43912a9180689a88048bab0c5c9974439896210e42ea85b5112e1fb43f280bd220627ec33c8db302220efc94686f5092225122eac25b0816131a220c1b90376207221cc4b106d225542da8e19112d096e12d895508721104257c5c50b8e16dc2de8e9b1d3a4452220c4af088113d62e48eb285bb0b7475b444188822512257c5f70ece))) (q (ReplayFast.packedGroup 6 0x14da356c04112aa17bc4b286f7078212c42d9889521f24ebc38e86ad0a8e14dc2e681550c6d1ab64a685ef008225544b286f70be918de4b28725135518d625893328c431f0c307c35b288517de18b92ee8beb1c8c9b645ef803e24a22f3c71d0c1d173687e90f921de17349b644a987ea0f0484884a9217d06361fa818c8bb348fc2dec26d269916b62d2878c874b0d6c3564319873e1e4a039c39700e503ce1cd85d881bf0e6489d401f8b7a007c01681a90d2a509c3d2887510b20db419081dd25860ed2055c79b237101ce18992ee80cf0ecc10f401f8352007c25881af12aa23ec48080ab0b2a257447d8909220e226c49b404387361e3a00fc1af12aa01b41df801f03523a4c37b848d0cf2509c48489c112b9007e0d7895513c626c41df8067003e41a41e0908d1376278c1fa85ef0bee010c10983191e521d0439e841114ee38840064043877e019c00f9069078242344dd89e30086082c79484111261010e033801f077e41a40218ff90c220fd485c83c1211a408c03980df04d20e94408918325be3d9c92b8f8f050620a206fc21500870fd4033801f21720f048468637077e41a44dd82050422408c7948269082200ec468401f9376278c0d789550bea17bc2f383c1004e17dc35086d106e201b40d4801f0086401439e832513b2037c8b4821102ce05c47a740df8bea179c2f786a106e226ec368900513c606a400f8043004e27648b480f2803f007c01680df0c6a3da2033c679035e25541fa806d0dbe1e9403389ef13e6164c2d68895112e43e488190310ed627444e7839706320a64410899a80cf06bc4aa867907ea1b7c3d2806d13262a1454185930b5a225444b90f9220640c4a06876b14761bd43108a1d06320a640338ce31301264e33c83f50dbe1e940d7895500da19f455685930b5a225c3f6867d100a06a44c949e38cc626ea4ecc3f50bea179c36f8eb906e21a824ddc3f50bea179c37086dd0f4a1a824c2c0351b9d244601a933691770d3c45d41b78826107c785418d831a06dc74884a91ab506361fa83c11ce6063473145af922203b448044afa25e221a1fac4af12aa01061fa80410a9e24c2257c4af130a1a8c2d749b1936229e425c8a6e936312d425b8a68895f261425786a3137626d425a89b093af24dc25a893c935b36d4164498580da25923e2c3090f89246625885b290130dac4044789847e3d4a257c4af123206a403686a312ca0fec1c48395135912be3c484af0d9e27623c4c06d12321a8c3c448919e32261479147898f120fec1ca8890938b180c023913e92330f0c1df84b1095e271497e8918938b1a5c33c84b1095e01b44b2895d138a23ac881876d06ce24224e2c6a326fa24024e0c3670f761db24ddc395269926e68c08790932f265c4dc90e10e9241324dcc7470e9a41524cbd05321d21d2c86f4985881e3cea4a2c171199122ee01a8254915702f40c8489ba76e20123ebc365048606523c4caad0156265a37bc5930b2a2712364c035069e0cf412a45d986e237122d7c3fb072a240212dd3b71dbd066620b8f0c820f16bc077c867113501b6077806d0f2e4de434a837d1a9a162400f802d01b6067409587d680db03bc0368761113e169c0cc88ab005a009c07c8901070e253491f92a901da051448888bb124101b649b80ef030a1d840368583222a169c0cc84b50ec2061488a858d020e22aa0ccc8ab04b603ba036c8ab01de06143b0806d222a169c0cc825b952226d45468387128a11120ccc76101de061403691150b1a22ac25a81078b66225408386f721fa096a036c7890ab21764013802d271604042f385f70e2222ac07783c1077e06643648a91150e280437d8385210e42947bb89451f4201b42d946c98d9203ba3c4c78901de22ac4da8595070e2a442d8894586ba225c45091030f860acc6b6876b28860ea454386f5144228f41848e10904f0e8441347b581c612c4927478981de06143b08945222a1e2437bc761030a44542d384b50b2222ac2d9889521fa041c4e08aa1249e470424980e314164e9452541078b2212d42d988972206114c1df83c50eae0d741598d6d0eda1dac44386f50dee19ec08389b9134e04e428341078b2216cc45087c32886225487e886903060e1c92781a5238220ec0738107051a209414b87b50665251607785e70bee160c38886c98b0615642c884b50b6622843e188990f7a225487e88ab0ec21b2454c89c1070e069c8e080e314160e8435e91ab104e4d9c38e834713de4cec1ac8a3128020c2442446c98b2212d42d988a10f86225c881889521fa06141ae82b31ada2514a2189b90d9229048e0910d12212516159888713c503be4eb80ef12321e5c4ec89450ab24e2c4fe8a79238226c24a2c79713b2007c016894522a21a5406f8984928b29e419d8944930b29e401380a3128b16444558761222a169c4d88a7f070e069c8e0895101c627f445d8a3a923323ec055895c81df22ac47d835b0156289c4a280ef2886211c434897f1231251645588fb06b6280c4c28945148d26165018797144e118445588fb06b6275c4dd8a75238626144f392bf112d29d645589d711f60d6c5138a031376510c4e88945900a1fb444b894493770ddc3cb869522a215644dd8a749407211c434894493771e5c9c591c3151a280c8e089ba94eb510c4904a27915623ec1ad8445112e) (q (ReplayFast.packedGroup 6 0x107c2ff80fa814f1d943b0864d04f61b0a048c03519ba08fc67e4045812e0112023c9111d19011601a926b043100ee01a834f067a094c8d188ba800b025c00281f9001d0016002800f006a1d943af803b1ff238fc02386110d8e3a443168045012222fc4e288af08c2453c8c186a105b2074430e84df19723a52048c17b1c7d011601a8ff91c7e011c1198889230622bc0bd88be807705d40078005008a106401d80910d8e3402048c03519ba011c30187650ebe18b445f89c5115e11848a7918305b2031c0e882330d42187437f8d048077003c04b8005008a029c20c80350ae2159c2af856d007603143638ddb117e110c45892b924b2194c048898500c6101c6cd40c5801e025c053849f08321b1c354926b1ce5029e01a8218808b00d46e1860502ea33a420f8039018a127c0538dec800b025c0078035069e15c419e855f0ebe1d8412a8489008a38fc6e18e471c9606d4305823f02a231246258c4513aa19ec2348d23000a086467480950072395c444862f0e3e177a002c2070009054672381cd1b4d001692b8ded000a354a022c55f0ae2122404b803502a20114314816104120abc7fc8e9503d605cc0f442af803e082401a87650ec6119420c81eb14ce1b746ef85fb0c921d1c6f14209803e00d41a7833d04aa1d943b18dd31d1208fc2328c4513b6103436e8c750bf5058600f855f0ae2122401a834f067a09543b287630c5617ec0b08dd31d1208fc23289da82c306fc317863302c237d42328a66808b025c0a8855f0ae2122401a834f067a095410480450c5e18cc0b082af08ca311411f8de3012a36fa157ce99012a37d20b0c41903d2369c0b08e988413003c04b81f9839a3a82022c045083205ee6d3841d02f633c2022c609006a07ac7fc8465006a1d7c32c913f115e01148a78d7507a60afc26f871483d71824023823f27f1054601a875f1d1a375c75d80470c2210640a881eb24be22bc8a7918305b2074426f82a70e2907ae3178633001a02547004151803e3aec01a87650ec618a476981510c5618cc2fd81bf1c01054601a8dd70c22011c92f88af229e460c16c86ff03a1025e1048096814f49ac71d4097801e1b2c0e682130da23aa401a8dcf1bf233d4752823f280d020e3b1876100bf190c39d400f9d6e05e40078e3700be079477a87491de213dc75b405f9c6e00d43b1833d0ebe1d841a58ecb0e9a143475b8ef10e7a387c2f0843c801f0f14687805f1d96003c0df80831d0207ac01a8de71c6e00e43a68ef10c46397c20e861d1dba1f240aa8dbb00c60fe202fc00f01063a04329805f068a0d2c75b85d3080e0c02041c01f001e06fc1e28e37006a379c3b2834f0ec60cf41a580831d96191c2fd86170c32185498f8ef10e563b7412a82af047e309a041c3f1001e38dc01a8de7078a343c01c87630ace0d143b0834b0ada105c30280831b760c041eb87c7230623541fa81d08107003c17d850c801f0b5471b80351bce0f146878039068a1d841a58e0f05fe0bf42008e81252a20448c1800f1de23adc1fa852303a21e2c3028eca80bf38dc01a8de7078a343c01c83450ec20d2c02f82d50106025c70782fd02b2021474092951022460c0078ef11d6e1e2c1fa8ea31d95025e0fa805e81070d141a5815080bf38dc1e28d0f0eca1d8c2b3856d00be021c0418e811b76025c77a853b05be144c64d81f90e56105c21b86191d95025e3b187611bdd017e02f8ef5012e023c740409780be3bd47078e370eca1d8431f8097102e029c96d825f1b7601f46b7826f28b63ba204bce0f0c7e017c77a8e37006a379c1e28d0f00721d8c3b088531d6e025c778800f100603fc05392db1b7601f42918d6f0e8a09bc3248ee8812f1d7c3b08e1f24ee079426f8e5f05763b2a02fce37006a379c1e28d0f0072383c02f87dd012d0f1675b83c50952082c3b183450ec20d2c17f82fd0c8638b227bc0350ec60cf43af834b09ed12a61e28eb7006a0cf43b1875f069612a427bc617135a3af2254c1e51dea38dc3a48ef0878b38dc75b83f5078910f691a84f705910fd601a8de70ebe0a9c15782ad1de23b6c6cb43c59d963adc1e292551d0218c401a8de70c0a0fd421e8e5f008e103c96581d087eb3b2c71b874d1de10f162868eca8783178439d43bf89a214f427f41cf868e0ce4164406d803e04240514041808201b47b284651eb501b6234846b20c901068558f6d08ce41d2016c12b26c9009e19383a8803f01044aa806d077e17bc4b283890082255497c802d003e1c744b28725077e01044aa85ef247e24f42d7818d1241007e38e8027003e25943928a39039e284a013c3bf003e259401383c1078629bc0e78a208787136c87d91c08783007c4fc81cf13e9009e1df801f0bde25941c4804112aa009c5378a1b06ae4d3491f849d283d009e0138155077e17bc020895507ea073c51084b7249e038c7de41cf808225542f7896506ae073ca0f43bf804e007c2f78965071201044aa89af09364c1444a871d0c6e43e40aa89b5096e136c4d1818d2852269a0c6c31725ad009e013802d92ca01044aa860d0bdd009e4a6872312c9007e35683bf008216a449e802d004e03e40208955003e0f0c1e2818d0362227c97d89d709523e421dfc6ad008225542f789650dee0f041df854708921d049b688ef10d22594020849b12a91d061e0871d02c6) (ReplayFast.packedGroup 6 0x183a33dc67b046a0c240df81bd063a0c8c0b7817504321de437b87890f8e1f441be85890da21dea3e3c02503611ee631d83a88f1306ac48a891d11fa23dc14a87db1d56252488289408def1bdc1d48843122a4c8c4ac4779870e0e0c4d447698d7a0a023a2c5a30a7a172a3a0c11122091cae4c39265131d1bde1ab835913951afe2c987828c0717c42fc888b09a20f7424286030b4e1cf211ac1c322c64b140b1867b046a14bc976423582c605dc32b81bf123a24141c1830f06b2405c7e382e3046919ee01289248c23162440642358752234c3a94025846a009419a81c3037a0c7c164816d258908d647e80250736258401285a103060e5c1cd85f10bf206f439e83ab122a247411a890484d309b41348f84846b1c941af830d243e08d47f243af8dfa26921b7c4c118a10096012836f0bd217e43af87130c9a000477883b30c210dbe012833d0ebe070c0de832101470b240998da0804b07040e1802506e21afa012c36f038200940e183af01450dbe37b867b06d627b42f485f90e2617fc1b589cb06de25b40de83b119f6414c80a8111287919ee33d86f681470d4c0c2872b014519ee1d8836f0cf61cac0de82430f111cae00e802b01ad1bde0e081c30d7f19641a946ad8d5a28bc37f8a968d5b1bf437d8a228cf7000c33d91288d531bf44c7467b86de0dac2f485f907621c4c47b8959037a24143268769047a405232cc01d004a00ac0c280d7014519364ac86fd122901de1b6801d038206f4015807726a518fe0df81c323e118de1858633a3a63b62318c59926da474c475462f852a239a316c7c3280118ae2bd84e109861a4c9b0462991ba3fb2308c66322c518262f881bf0bf2070c17e8303073e1cea301c5f1004a45dc29b45ff93961bf44f645fb866a0bf22f7c6810bde1e4c2ac856522a20ce433b45ef866a0d048a8855d0ced177e0f491a48ba71ccc21e45af861647ca244c6bd0f290d2638692ce857307bc8cb410996ee1c9459940df81be0dac1a4810926c9037e2d783991a06089c1b5912918f20ae406f90f503be014c0b981cc81bf0e641b583b502120ae412882cf044e31e430e81b50d8e037c90a41b5850a06d413f42b9844e445a0eecad9096a2b5a06fd22300fe037a084c2270b5e0dac1cc810919b639241a941098b5e0e64681822706d60ed402881cd0d960e6411385d321ea0dac2d782b906a6042424480511a0607341da86cf03b91226040808704fd077611385d321ea0dac1cc85af05720d4c084856103ba15cc24481711baa077c028844f02664aaa0eec399044e174c87a836b0b5e0ae41a98189032e07722e9c3990b5e089c1b580511a06073436383b48b5f0dac1a5803505920b2c00087630ebe04cc388931f19a9162e01a834f1176094c36381cc8ae3008400b80d88acf26740d2455f85324dd229dc1332209148e14c83170599101e20387ea8a1b08bca0e44f78b1204840ce44eb879213aa254c61722a912961eb8790893f1ccc39680a689334d1487983a4892f164c3dd936888af443c274444386b61ee41d2443d8b4e1e3221bc7ed220636cc888911e88530ddc3bb4407a1fa4702200c5a50af61e441eb879287eb505c8e043d98dfa0c4446740a18236217204dc0a1013600c21ebc64922a219ac062419b833619ac38186a087a702048bc43c58cd6192c053406180c2207a17dc10505ae0a5c3f3814a85b7236447190fd0f82069c120cdb304821f9216cc5a304b90b1e02a8c6907de188c3bd42bf8cda02cc22f401f803e31aa15dc01f260d0abe00f922c8523007c35f4209803e244a103c01f199907e600f8cc083d7007c66b41e9803e31320f3c01f26e5073600f82c68213007c08441b5803e36120cdc01f033505ee00f937082e7007c4644131803e04c20b4c01f2789058600f93da82a3007c9e14147803e484a07dc01f23fd03de00f91be818f007c3bc40c5803e46d2053c01f0bf500c600f8030812f0dac43d407ba2ee17ac22f406580ca3e5c24c909680cb125c24e8f88801f01ec2144001801e195c0008035043e05dc0324095809e0fa2048d0f909b50196032800f000202443b185670ec215b446a81e6812349ac032c00f0cae000401a80650435023e1858ed680cb00040078163068a0d2c17e81e7008f159c3b0856d011e3602022c7630abe1d7c2b687130e2a188c280403b8e2a48cc280400f801e00ec0008661003e1d943b192c51b3900ee00780010ace0d141a5856d02c605dc0b6820b05fa079429a81471b0e399c6d58df9106e3ac2007c00102d200d410f40018002003c1d985c92451001692d8842800305d4002803b012e003c01a8045008e02440008ff91ba6375c66e8dc7083e17fc45386dd115a08648ea80f7014e352a000c0350ec2031403286051896086404a88af115a460c8ea8889000200e46788ced094a4a0c1488d00812b025473186312621025616d93110e42025473d40c59d123aec67c8e6b0c1610541ec4091808e00ec3b2875f0c3e468c35086c701223a2467c8d331cd6115c75f4091803e024401a87630ec201944e98c4b188e4f6c10c862b03e64c4460e88af0d56460c2c58d38812300d40624047806a011c8d186c7012203167fc8cdd1b8e346422b8dda812308f46998ccf093e349a023c035008e02440628dd71d76127c73740c5812200d411f8dd31b8e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x740a84511803a224a07bc01d01ed031e00e80c6818b007406240a7803a029a018c01d006101be03785108df31be43bb485d86de15ac73248598b0a448a429c5a322c121162c884b7118d18261bb87168ad30d0c2b4879288d311a405486088a9315dc26285490b95207e87c90fd0b42207c0d24837a1ba506a0d9c3a1036520a68fb8d6c903f4d6c31e47ab89a214f429a466b83ae235a17bc6e10cd61b8a026c21d009a085a179c2f705e60d4a358c10300d21eaa182c06901520c12035c06b047e1ac23eec1850b4e1344242888a8f8f0df49d047898c2e18543b9476982060b7c0a5475b86221ee23a2c5a70e8917e61ab85f886df15fc1b7462b8f4618aa1a4c541069101161c680448beb164c2fa42f188320bc23a2c155238d1d062bb87448bdf1e5c2f742d98a7a0b62244c3a109110efe2bb83be86a30ddc1a844798c2e48d20f5c34103d50afe23c82be8de71a2c60c467b8ebe3562175c39d05d517e618588448be30d5c7d845e986f63732252c3231a9d07ae1a781ea8803169c24f8790857b12dc2da40ab8b4e0dc41cd80aa846b0a8437940ab8f36129405541c1825a18420dec37d01471e5c6a6407789aa1402017c22713fd00963cc8400803b009403b801c803f09a47cf8267206500760178025038206f400f935304ae43d41bd8379017a0074051876914bd028e00e80bd01460e1433d81c386224fea051c67b0eb6282200fc02f004a249400f8335070219e434a895906ba1db447287c307520c2418880a3122906fe3af91e8803f19e434a80030be217a40df81c10bf2070c0de823506a6007c1bc801d0cf624341c28959057a18dc18488b7123908d63b08001046a25641ae86630eda458c4728309173500be017874112491da64bd875b8fca1fd4472876a8e83009403bc1a900ed00be01780248c7f0e841a9402f805e18fa31bc35b0c6d18fe31f869726a60cd4722463f837a06fc0e08ea704ae094c19a82810d8a3f3c8b1402f837a0de4017835d06ae17fc5178323014500be0de837926a619e42ff802f0c7e39141ce87410612028c4144741837e5004356884315561c6688191ec8c7f00bc33c863f13860e241d48741108518fe017867913861c6431f88eb0e83440c8f689be8e3300bc4e18593035626f231fc30926da1c7431f830f13511ab63ee94008c9b1d6c61c4609807e47348e842b786160a5415b402f837e070401745ff86f63782221c7970d2a4de21d7c16f25010b6e08d8311088508d61c48385141906ce2d28792803b007450a402f87421da200eca2f0cf600744148a0f070617fa00ec67b003a137c11a8a2d145e00bc1d7838705b60c240d992f90c110b6e11a8a2d0cf6007426f8a2f005e0ebc1c385fe8367070c18487490c1a223c519402f91e606cc67d8d6d11b243f44d283870b2a069c877806902060b6a00ec2350d5a00745168a2f1ada238c43485b10b2a269200ec02f003a04ec33d86ad0bd217e438c83110c9a2a5c35489b68c9b046c7d481791f6918c637a8740865b4e0c2e54235846a19ec3188323061217a42fc87130f8e1ab41ad832d152e180c1c389b6865b0d6c3268a2f1dbe3aac3f6832d25c919361ad860322ea0e1c4d246318bd217e43188713046a19ec3c4881f0bfe193467d8111220a20dc8ba8914906f0c44511464d8c6219322ffc35b037a0ea430182bd27f6210c12191d30bfd20a6188830f141d207e2f485f90e2628bc188878906b60ea442187ed1dbe2a5c882811128291e261c383890f12204c4e1463181460cd4318423592b208d433d881f102606f44148939121a470447e4829a3a61fe240fc23510264bb23c4c387070a267a15cc315057118c61b98e4525d913c616584f10591126615e824327f508d633d82350f120e242fc85f10e7606fc0e1849906120c4418182ff027a0cd405189a514524d1487d8e8e8147070c0de80a289331e241c4863109322a7a318c78907120d6c0de881f0c06110c37a86fd022218c4514481f871212623c4c5f90be21cec555881f037e070c0de830906220bfc3c48a32903f0d6c40f88432802270a40fc1bd0fda440c6d9928d0ed6044437a8a330c630c5c16742358cf608d45518a4f0c1e210487e8951138508d61c48235074a210487c93451486439c5444235861206f41878a4914861c8c31882348ef316943bc48138b4a4e4a3eec84121fa43e4015472b86ba2eec88f467b8cf625e41c1830f0e561f744c7867b12f20d740de94431086440c6b6876b0dea358c4bb480d9086510a401c6fb119d1f76191867b12f2263c1ae89770ed623943e194428f8f05bc882467b931e259c33d898902aa1f1c35489768f8f06fc0e181bd062e36a43c4c33501451aa61ae831110261daa33dc967131e19ec18b89770d520c241ae9401268e210a3bcc79d09c11d566b686f7a292111233dc50b0c1204f42cd8387131e0d7433d89770622159a33dc98f0bd217e40de867b130e1c4426582b30df60b3c46f811126ed19ee0e181bd02660b2419a837312da0a2c72289708cb316542d846039bee0ea2022c1451bb100ae61c8e6d26f9009611a83230cb219ec11a8025122a17a400e85f900560c740b2817902de24743898717008a23f41be85890fb606744a4860301b5009601289250cf61bd411a8309037e06f447b831d02ea247410c86570eaa) (ReplayFast.packedGroup 6 0x1bdc47f8593122e0d5ca008e4d1082211c87e8869187216d424e893a8def250c09c8311122d141e2c983b7077a16c437b860c827313442c1890f0e1a3a2c09c8c4f2346141a482cc690f8d139e19481070022139c4828aa7153a2aa40088589003a29742d384430f2e4e2c4f4828b140d24463cb93790fa21a0407b89098d72174a0e0c75f0fba0702482c4e712b624141948589121200744b149099212249a487c58909a21c3409c853f0a052426482890912c6243c184830f1bd6247a484c9051212243e16385910b2a26ca484c30f0622284451a87972385241e1878311148a0d445154905820e252a47dc5910cc9139e43f84e711fd1d4e32b8752911f1cdc2444885877a0eec0c1859510e50ca6008898d110a164c1948968910b041c4c58011131a0ef41dc83bb132a169c4b481830b2a22144be839b111e26443cd879110e623e673f851f1d69223e008898d09ce25a2442c011131a26544b481071316169c27389910f2e4e2c4b989830022263441cc0ed247d139e2ca888e820f041c47c43298eb20ca2083c01112a620e42c78885076e0eec49a88fb09ce041c30844e7876e0ef4088812d09ce250a47dc4b5127520e641c888591fe21fc4ad81830b1e2212447c183110b0eec1de875710e521fe0088952907306a41be887f1072028c531488190de2a6a43fc88f06fa028c4b1486f8b1e0edc1de85b110de1bde16388970e924b72194c3bd0776060c43942c7877a0eec2d882c7112a0cac194883a88db1bdc3b5432f876e0ef41dd8e5d1cb221ca163c3bd07761ee4197833110e503be077846c82ff0df42c482c70c2201640bf83ef0c3e1f1a083c0bd020e11b2437c3bd077248e48a58444907320e4197886e8023004444248398eb20ef41dc83bb0b321c8c44047aba2de12aa318d37d093a30e22edc459014d155e88187ed1b6618c4946453b8f46212a112d3eb22f1004647f8011044902862d187aa8023028400883871286152c261877912c621bc4a585a309a21d043d787a3108223644ad918f251a245c37a853a8143004426f887f0af20ef43d18d4d0d260ddc3b980a1122d0046008893485bf04c401883e50a0109b602a88a28367491c8bc85e1002e0faa0d0c3eb077d00460d085a50f3a4e2c00881b284c71e74923932d120906ce497890911fe24ec48784b30bb506864b1875903424d240d988ff120e098c0c5822484c7060c1de83bb04c623e20d0c95b12c608941c48757077a0eec0c088ff0b4223ec0d08839105a155c184813d11de238c3fc87f526fa18f49468c3921e21c7416f826d123e0ac448792d7122d06ce2d081b2921b0fa41f3801725a524261c283871341241635c85ac90ff250c43f895a9203178c22f48fd87d20f9c00b93d291f7060c1de83bb271a004a2edc0ed0bb522fe420918e91630d0c19d80248023004447f40a18dea0282447c38910dd220e37f80a090df0ef41dc859910371c8c441934490030a6418b888e886b0f7445886f5199650dc33c8435238917761879264897f20b4475934488571bd43b68679199506ce2ce89b2802300442a783b9077610ac2408799096212fc49a893b0b3e21bc48783a103660094351837d06f612ac47c8907257e21aa2edc3b90776167c8b881a68857258c00887a30856176c25f89348bb7153c008857b0b96159421585a10eb2060c1de83bb126a3534349837d06ee33ac47c891712863f8476f442b802216843ac8183077a0eec9a48907044a098e7f08804844b06ac47c41a183060ef41dd855710020692009c35d280100464ad888510fe250c21588bf0b3e00440d589828023221443f80110dea1bf4545853b143d00461c3835d0eae060c2ee80130022002c00385db251a33ec30188d911c62394187831121fa1f0408f87e50fbe1f8c94f881b029620f40d0823704c6089245fc8bf110923de22d8130917f13143ab854f03060ef41dd855710721f0c4718d6d23da1dac37a8679199622fc29d8916917f29f45158887035604cc4f2898b06e6183c2918a44910b06bc493487f876e0ef42fbc6fb23c20aca28bc3bd0772051428b888510022542215c3bd0bee1c9c1c68145085517de48f859b03060ef41dc85f70eb21c8c28a88bf10fd17de2cd8183077a0ee41dd895b0eae20b441c884310fe238c28b8515027a06bc38e876b11ee298c50b839f0bed23de1ae8387285523ce1cf802490df167c07683b9077612c4256886f10024702473c36b24052376327800e91ab092406d48d396b612d45b248d1844e0cdc14f8255224e014c01848cf873a07bc14086ad068e0c246a048c991924204208909e9193107420b9062918f43f487c864c900f0a6440348bf87760ef441648bb873a4e3a0c7cddd031d22de1ee854d0afe04b4539885d2582135426981610196026c32d8450916315fc67d928d0222238c6bf92c0915f1a1c05348ada74e36a2453d3252025227e34b914085130cfc144489b874244ea449c0490356486a055c61d0cda029a00ec01d0155100600e84008bbf00742ef409b803a026a1e2c01d0789127e00e849e87af00741eb4025803a0092444c01d1bd10aee00e82ba855f00741574291803a0a42104c01d041107a600e81e883cf00740f3467b803a19ea0bdc01d02f505ce00e817290f700745364131803a04c20b4c01d02d1058600e816082a3)) (q (ReplayFast.packedGroup 6 0x31c017876105ae06141bc849916160e841138353044e0e8435e824722761254377865102f6449a24ccb612752470216bc5ab018e00bc0d8822187364032063c0c70442165428b4221818e145c06382d716e22bd41108b4106b200bc3cb88bd26f22d5c346868109320a2c58544998d7a177c5b08b31002225aa16bc3bb018e145c9518af504422d041c382d7161600bc24c82390d522c7c35e875706b2031c0c190fd0fee069c14980e3274a2cc4187872b0646345224cc02f0d7a0e1c8f688b911b20c3c87e8b311ad6069a1d2c30f0f710b5e1108b4105162bd2110c1a9018f031c5a08af5005e0a2c58588130361031e1108ac315ea00bc0638b6f0b2a031c5b7942716ae2d84402886d12d508865618af516e20e945a083bb070e00bc1458b0b0d7a1d5c1b281830c4243f40d381a501c6209c9d2822116621fdc16b8498874b2bd41dd83a516e10ef637a8fde874b00bc5b0879f074a2c7c561860116ae1d5c1b2862121fa470458588130d7a091c5b783bd071a2cc439a872f02c2447436f863511c50ef65b090fd23822c2c0c181a701c6209c11083390fee35dc14a831b16610e9647a802f96e600bc58583c316c10b861ca8759030643f487c82e10fed0cae1b582990c720caa017cb73005e0ef458f84a715ea0d7c1d281a916821544598830b0d5a078c39285f88aa307bc18886ac894f0ef41d28b1f0b124d2442a8b6f1682463c8db884127ee2cc21dec3bd15ea0e941be85a109ca2d041ac81ad094e2cc21dec75f074a06148868b3126924f045b7402f96e62dc40178af5077a2c7c1b383a50b4206a45a083110aa21ab40f78b30877b0e942d081a91682154459881ad85320c546a0402f96e22dcc1de8b1f06c60e941bc82270b4200bc5a091b716623484185876d1c9a1ab433c86a304aa08140d587a90db500be01781ac877b0e941bc81850b42037c5a08551077a2cc22a8c35d094f40c48799442877b089c1ce910d1ae631e436481fd02f50e962d083950aa22d041d28b1f117e43f487c802b0f0207bc3928b30874b0e945b88ac30aa22d041ad8377094e2bd41de8b571a9a38243d187050e162dbc0b988cf27822cc21dec3950f5a201406183bd06121fac7778b30894f129c56143a5958615445a0835b0b420e543b48af5044e129c58f916d0f061a8c3d08ecd1d820cd41d28d3710811e861ca87f9108630e41d480e306160a141ce8b308ed32b0c2a88b4106b60e543ac81830c4243f487c802b03de2cc469082e113f608e43fb4551958615445b887690f4a2b0c58f83610732438c598837120011da6561855116e219c61b884e48aa30e644a38369192a2bd42a88b1f0c4243f46e081179d1e045c61c46218fd623643eb89fa8aa31544190836b0732126c44a889727de34da017c3990b42089c0178d3716ae22544b58b608aa306bc5b7451783562dba272c7a506423ae2253c227236e445c59880bd077a2d0406fc31f01bd0ef61ca93fb094e4daa1ddc59f16c10cc61a08820835b06b45b74117800e1bf4034911d19f6238c08181170f82052c3f292bd0fcd0cae3fc88eb0c7a3a3c38e813d00e5041e3cb887080231e84a21400b8c422282003c8ff10fe22143ab895b0022001c2a080070022041c43f8885065616542d888970fda064c08883bb077a22843e1833109a2160475a85030e1a28d4899800a877b001c008887f110a1e5c2a08eb48773169c19a833b0f264f4420043b78b4e13442c0875f0ee64544384833506761004338879280171e94531400790fe001c1958884800f041c43f85950b62225c3f681930222001c005879710fe041c2d888a10f86225c43b83bb076e0ef45318a9b1252139451a86f506ee148c3078a5080170eec3cd8962800f0044285887f0b2a041c1dc88850b623ad447c83310656225c77992a90fda064c005800702f205dc71a8d0d065f1da43e58850858f188c1f3401190fe165408383b7077a21cc44285b10656225c45087ed10ee1f0c0c9811100220cbc28b892f14b62a4c163944309ca0c2452286f5100d145e083887f110a0cac2ca85b1112e1fb40c9811106624aa409e88a10f8621dc44a887d077a0ee428b92390e3a154452c8a3f058e44cc1cf830925de28922a8c87f076e0ef4437892909ca28dc50b86f506ee148a197c87f0776298c4408aa4802321fc2ca8873110a004419892a9027a16c444a887d07760ef41dc879b154a145c91c871d120d004643f801107720cbc73f85511d69241e1dd8a9b14a224a40398a3490e721fc2ca8873122e296c48382c6922f21fc2ca8517123e21cc43f888506620cac22288a10f860d4448b9133124d21ce43f83bb110a258c2c083b70f36249472e84f31d690eee43f8593020e0ef41dd8759030221ca49ac6f525e524c62c080f70ee524be5498a2b1253041c1de8882924b0dc43cd877692430d6c0a2859b0acd247626b8cd0922b19b48a84913852a0c3475545ef8d6a17ba487c0b30061241605e81110c211bde04f8d51013200c2115c22b04523dd227bc37d0c2213dc094803089770df437b84bb120a184245bc15301a2057430840d18196034401845078f0e0f5a273c6170c2a1f1a194c4c1116d041e19484e710fe041ca1685068def0164359935f0f8d041e08383290a0f06a4493410790fe139c19481070a0e252c4ad89430272) (q (ReplayFast.packedGroup 6 0x47045574973826639a24b8cb0923822d7a4b6c373133125a65ae84b516cd259e3278643089d259624f843c810b1344298808524cd258e9ef80a51f6d25861c4838317e9154e2a985b0922b161415d44f589ea439233dc9150cf5257656a84b715b1256e55d84b7157d25665b284f52239223e2d3888e92ab14d4298815324dd254e6448cbf1dbe2efa4a6c6610db9252e029921a929335b459a4947962a2cfc55c9175168921b64368b6c925f013c900490795723b7c58a40378b5600dc0d8486d95922c948ba8b7890b70cd496147a1830e35523c3caaf159e2b6c8ba8ae0826f24bc0668030806f06141bc80370ec2169c3d084d10b0604dc42d8541111604b42ba8081033a032445f92690a66108c15f87868f4300dc3d08801128a110c2d88897120e10c688184308f4300dc1bc844310da1e82485c32312151e864a287a10b62225444b88a121fa440c3e1843112860c3c0098b6523822c3a4a2c5950b222b624a1cb0123822cf231fc761044e18fa48bc3872831241e44b88a122061f0c03883871052506459147878cc61b8c3c386dc9073074c70647a1965a2c9c57f883915a11a7e2f083ee8d1316548b341598d1211ec3e3415782b2055c018469d97b60acc5f043aba0a605e486c413983a643d2077c5910775035635a8676806f00dc07780d516ba2d1c5b3859112d622843e18ae3070e50646b48b2481df00dc34e813901de0e2424d934d0d3e228435187c30f420eac35591b1129523065af83c316111a760778037093622843e1869d0d3e0eac483894b093622843e1889521f2136c3d0d18f16351a7e392860c8d3b35a401b43aba31e2c4a077c0370756035459d8593111604b459e83c70c2225ac25a8453017a03ba1d5c69d01aa00dc9e08b27120e0eaa34ec0d5006e1d7c0c293c1164e44341d5453f8712225468f88a0865f2c3c1e18b64819f2b6c9b48ace81372d5425a8b5e80e32cfc5a29369162900de06a80710f4200da040c69f111500de2d587a90a164fcc34e85b1112a225c87e90f9220610c4430863d1d1e01a4067808123ee1c5486c817102ee05e47dc8f4520a600dc1974081862e0a64016407181020de448b8583026e14fc445812d1a0e188c0ce80c9117e01c491991cf1a864e1c0e44071826e0de42c1812d033a032445f8d070a7e4b34460870701360ffc6a1808900e205f248bd3f30a8e16ac3d485b1112a225c87e90f9220610c4430863d1d1e1c7409e8d43114a250c460c37902564b3448b48a58ab64b52430cb4716f20acc5b640cfa7822c9ca168b3481030de4067808110c2160c096921c90c3038c34e40cf81c60354067869d0f43222c09b869fa69e341a34ed3f30b62225444b90fd220610c491f8c39168d10c656d8ad305662b82067c3790a8e033c4a4888b0b0604b409b8d07033a48cc06488bf0a6d033e2a380d506f210c406480cf032e4b3445f809b27b910c6627812b033a156c2ac85330a6205540b181651c3e33bc167829d0a3a22921d5c59316762cf41d58b0087bf0e543068ad2860f0a6418340d5928e10c4890869f04ca332406a837907be49ac46086d7138e38aa1efc431128a448434f80d50b0e0ffc1fe84c1091e123422d845907be1444018814f275910c6890869f1992035434e86b310c234ec2b284308d3b1a7c66480d50b0e13043d0848f0ad610c60b884308d171a7434580a6928f33242d5817110b634944a3492f925e00c24a5d18f15f925262d589478f52250e38a8941a3ee436249ec6c30db524ee37d84e8927300d46c441999e4e0bc40cc9056926f0e241c99412919301ec2ba489191922242497c1472575012e02586109253404c647492782aa0632047c357011d247e45087c3283122fe0a988be922f06740e4c0c90391241e1bc8185044e0e7435886950bfe1f1c312871691ff1a5489344f7817613da0dfc29f037d23e622f85f30bd61cf247bc6950f8d23461138252919f151c6a147018e023002436c2270b4e0e8435e84890e5a1ccc43648bf829e00c2452c8a50e790eae25a93b109b500b61bc802c863f0eac18f90ba917307a4123485d83de0c748dd436f99ce0dbc42e93eb11ed07260678030838f071c0e487b6914b190c22648858296490400a46c18d82183a440ccb50e4a324a319c30f0c6521fe30386ef1cc121ce1b0819490df1aa463f486d82f63c6a431c6610dee4f8a403c79f27151f2e2ca88068f6f1edc3e548518d7a0e84113849525a120fe8a48886886b153421a48218fda43da403c59118151fee2ce8e4c8d631d8c8cd4007800e1ac2182c007060909060038240802b001c00a47cb800e218a3ddc00711491ede00387b68f63001c3d847a18d2e035469847698b8a3cd2356c5c90b8a41ea215c42b223d0cae766889686270c4c19546358dea35b22a8c83f08dd145e0bd88d089e3162442a42618ff21fec40e883504c1129e22991c101da1aac998402f805e2b7224cc37303a60a6427843bb8f764b6216bc1730509031e9dc8804805f031c01782d70886031c16b93490362031c01782d70f36088216bc3bb16e20b5c5b781ab15860da4063802f10262c2c1c881af168212643fc90fd0fda440c42087e513f60ea405e86791d82357c58f4499805e204c2538b0a85af031c24c8b0b044e0b5c017879f1682209c1c380e32755129e8e08b6085af) (ReplayFast.packedGroup 6 0x30ba25acac1100a2bca22ac87510aa17bc0a885590d72115216ec4b505b90ece113836d07361d8435e879f113615a43c7887f0c7d09f611689b2845f07bc1be827d05061aec11783b293ab0d1c19c82cc8f8b440c1ae8d6d0eda1ee437a86790f89274e5758805157127464438ac6939f308c4028b9e939714646c68bd4938f1c8c98c42e18c420d7469082e1047227ea4e1c389070e301a36ac6d52885045e88e88d921fa045a4dec58127ae0eda263c4c70dc126ee1ac835715cd1aee35d8e32936f4fb45a249b3873a480a4d2caaf01862b2a0e4cb6503922afa069c03501a526061ac8c5692fb1e5c4bc48078b4e201a4bdc3c316a525de1b383ba92c31e7c8e149598b22164c607494d898e3da2124c2490a6124e65de91c11711248655f880515e123fe9c08ab291cf2b240618afa91a70e3449047dd8ec21f72462c691129922de3cb898085830b0449c485d873a2172016c3230059227e1918de4829f053c45b4397872e239a410c35712f91f8e1c389608f6f0dec47f4787806e00ba15cc39d0571180e1ad86028acf0e1c2b345cd8b2617320cdc61d03351dee1bd86950ef51dd61c28389070e2f8a36ad0f320251aae3cb85ef0d551b261ae87b88d570ddc28b81510ab61dd43468169093e334230ac35b0f71162e4028c3a8a2f0ddc0a8877688bb32ac1e18ca2879b0f3c1e687b687670abc07b86c70f8d0e9e2c88bd8802b1f8c00a438f8b2216545fb42dd872225ea12dcba1110e2e2a0fdc3770e161dd20e4c60115e1025e59d84b5167901e622e93e480af078402b80530c21012e024804a80cf1ecc2264037806e0db403c900f006e01e404b806681a7089c0fd4097913e089c1cc84950d96025c90a827b1baa0a8204bc89f01a60db41cc89a505b9019e01b80790732089c1b680cf00ce0c6c0aa81a90d6219ac0bd894b04f9019e01b87a500f2033c3cf80df0732089c1b6806701c64674906858b06a641448fd83250352252c36886d5012e150412d8f5511a6077464a927d1099019e01b80790f4a033c06f879f0732089c1b6922305ba1adc36386cf0d9623148a086c904aa080c192806703921bbc37580970a82096c7aa88d303ba325455f84b51579025e9f98821012e16c212dc969232907564da8ada819f000c28b8e48812f225444b8d372206033a03cc03703aa096c190813300f2074c04b426987662aca03cc03703aa096c099807884cb2acc1e18abe80f30c841b6896d0da201e212dc03706da1aac80281d510ae096c132838f09620e9a132c221006d096e355803703aa06a42a0885709a20db413485a708aa35dc35c89b302ca1a4499e917704b612c437186150c2e1864a18857084b725142d98895112e43f4881897704b609948e0895916351aae01b81d510ae1e7c13443a78bd20294331915b18410e3e4a285b3112a225c87e91030f0e096c132838f074e0f0c3928b2c84d309a45888ae3092e49322f4c0a50cc60a82134c94504d1125e5888ae301da2d9a1d9d103137509a62d888972206096c13283c316ca1dac58d4265961e1dac57e425b959e1dac57041d584b607541d9803706da401419083b50d2a099442a85590ab60e044e193f30b5616c444a90fd0f0e23049a687af0d46151c689425b806e0db41d981d506420ed419f81a913864fcc80289bd0b62225444b90fd12ee4f0431c8b3483ab270c01b83b3092e0db480284f1104221d423d8695134e09949f98325201a1aac2f48341264e075412c921b0ae245a41348b0915fa096c559482196da2c945648913166d125e4e18497006d0e3e1c789b68d571b0c8c344978352125a1d9c0370f4a270c1b683b303521aac4e386d127e626f42d88895112e43f487c897710422c3c26d8b64938f1aac01b83b306da01e24decac916f22db44c1c369077523a69e08b3491834f045684787937a2c4203cc8e903a634440b682c9053201e2355c03703521e944e1849790da1e1c1ca89831182125c9a68afd0d562c6a067c0cf15c127163e990c8938700dc1b6900a93832d7c5968abf12262c6a4dfc3690b2a0eea4decb6723822b8a4ddd343104126de1c98afe936b2b3c76f8aae80f301e40bb8163130d26ce35a89a893631ad405349af8afe0f8c28049ada4664f2a4ccc9990a6d26ae33080a693530e6c20049a7a2a21dd42c093be85430c9410e41fb83f60a840368352934b089c89c81f102e646bc09b466b83fa266a0e4c22703e219ac0e491af01f5252e113836d129523161cc822706da0d4c36386c88a2f19e446242a1854207f428b49a399de01ca3e7c4d10f9d185630a8ee287fb0ff4321853693430d1c0878146933f135c0cf499d8bca44da4cdc7390605266626b873c932b074c0e791169327193c8414991845202ea32ac1f70ca9263e39880a6846b135c11a42499fb214ca033c1a9075a0db48b9806711d2486406c82490052482a4c6c4a90a6d262e9358fb7060526262ad8559114a3edc29942358e6208d21fcc03b0a0500e601c83f8929745044a582548adf4bfc298456d8ade15b24c3d15b244e14da134c39304d10fee37082f70d8509a613483fa930b46bc345456d8ada3bac1a9498396462c3c5b28b6b15c22b1c2038ede930317bc24f80a70d7210f24bec36306c22eda4bdc0ed0d110d262c0834892f3169c9c5492b8ab624aa4bbcabf1566)))) (q (q (ReplayFast.packedGroup 6 0x7a4149830501220ccc3c3869d09a215fc2a08595247e16c4076889705162e4421b8c528667024419987870d3b165491f923b01da2d7c1dd8b648123145c01b80908c2b0e4491f85d9092d0c16149830503d10e9e1c88595139a16c495480ed112e2ec46578a570fda3dfc1f043338fba313a182c391139a03b459e4293805e09a6569803724a1064646c88e321fa1f040d28a0f1b6503060608119032108ee1c385950b6248fc30a92a9112e01a418787ed017d07a60828afc82270e1c2ca8895112e43f43f690ef034e43c49b5811902260c12082c10503d208ec0d48787088a225c190836b04d108ee08281e915ca2b34190836b06660d9c2ca81830eae16c444b87ed220618e40ca876d05260a6411d8aff071a2072199c1a9156507a608283a703d22c0212dd119288507a6082835d0b2a0e1c95190fd21de04f40d383bb03061d9c3ab85b10d92225c4348309061e1fb4881844107c235b48f686f50cf20ccc4c08a1d172e04cc6b18299073e4d8c4b681db06020ce412d81e91aca2e62199c84905260ccc44f823915c90e9e5eb869d12e60e9c2d84973939e2df41ae889712e61fb48818373032a47b41218bc0939f50b45f183750256160c6278973088a2f742a084d10fba08dc9f3497386ba225c45091030f8635b4a2186f525e62f5234ed42d17c60d743b38bdb0d3a0eec472858f0f862f74a21880117a9243e9dc83e180d227b40c94105820a2b3458781a910321e94a13890f0b2a16c444b87ed112a43e487e836b07c225cc802878712a2506c63049739622506c4e7490f8b2a16c444a90fd03f6145c97443e18b2a16c444b87ed112a43f4285803716220e549e0930518723a3c38e8069027a01cc5cb8c5f13ee02fc60d42378b4e1d842688973259a06142c18c4f14e600dc74b857507c2243a082c105159a08dc5874015807a005211bc237144a0e1c01789151621289611b8387144a4aa24e7c9cf18d928960fd802f028a2bfa11bcc63046e20f644a8444846f43f487c8951283631640fd8c64820b2b3458785171602289401b8b1127821d641c38595030616c491f92a9112a225c450806921f21fb40828ab306b64dac5728237107928961c3851706ee4b3409585890c222c449e08aff0a0f0a6418b85231c0a1c142ca85b1269a2254351881f03ea07dc018816900f20aea05fc365281202fc0c9803d0a0d235618b829906ee061409586111ffe0b2470280b111a9288e18b81550e720c0c32985368b2f128c2cb4a2186ee353250fc377014528761dd8b9c8de317b476842a58de20a92026c217009a484202ec2cf00ba13cc9294a1b912e111250bc797109528560ed92e691031c8c4404a138e4e2cda508d031174d281e1bb870d1c1126065d0942d17452476391860c81230e8c9f985b105164c4c44a809115e1245639193048f8b1f1444b48cd9fbe2d723ddc35d1301100e3cf86bd08051d4637e8751264623322edc1610bb50b7e2bf82de8d4f1a9435387ba8bb712348cc83e30bb520bea078f248fd301641f54743998a4fd210dc7e904350ebe0b7817923ae0eba34dc69b0e121f1a392c341068e0c7417e42b586ae1c9415a882f26d91c6e12b82590c4a0d043a14687917e4eb2013c173004d1456355865105050a5e2658514820b04141ca85a128361e040a5871f052e1f9a326c8eb0ff219322fdc3370bf50a7e14f81252695177e3cb871a81ef1e5c2f785df01ed129e2d084a68523161418b8291276a1a1c15c429186ee0e8438582908ea71c743a94909891a123c1f2845b00612216382891c8a0f044c44242918e0a141c14891970a1a07f40a845078b0a141c28681e88d0f1a1c34c81e891e31a6448a405786fa16249bd8056916f0c5c09c81d312da0a1c1148122836b0cfc1a3829d036918b631e862d11e11c6e3e893bf0d5717bc123938b0ab20312346c3170532055429742fb8eb2060c87c87f70c7a1c7c17d44018bde1e5c4de88b70802127c38192e281ef17bc3cb893101ee1a3450381688a2f1e5c48486aa83f717bc3cb85170e361cd40fd4331868e0cc2419c30b05690ade15b88331fb50ade08d82b68247048c0978030856f1bfc15b4a0f827a360a4dec54109a226f2506c31d1f01282e18787ac84bb150412e4a09861e234a503c1e923dd047e2658882802b005408f41bb837206ec3fb4a038dfa0d8c41b493b899624ea500c4cb26ba4b62257c4af268910e61c484392689165e2cb9396804b0ddc012472f8aee140a013c5a1070e1c94187884d26da038c47688f1050620d43e181e3004e0b9a21bc369086d079e1cf84fd0f26079c39787350d6a26ac37149ff918e1faa4facd8d13e927f60f484fc92971a1424f4561a55e46a437144bf82d245421d9c759099612fa18fc80707650bae113836d0ebe13c43d288550d2a1edc43a8eb90ac2252c8d682eb063d27e663b918e880f101c40249f59d1e30e431e810301d21c9444246c18e4a1b024f9c39d0d6127be1f58019002e01ea0dfc227073a06fa125d26b0505073e12581ce93db040c12049e98612004a4f3c6fd0622180a4f2c13d0141278e0228ca493b70e0c30a45178f2e17bc28b85df8bc2177a4ecc9d917c907ee39781e902d207ea2efc6b90bbd27662368c048b17162c5d849d786da35da44dc3151b5121fe2f7879711721a348a8463f92a2) (q (ReplayFast.packedGroup 6 0x16542d888a10f86225c3f6889521fa0a9c338837702a208ec1c3835b247e43bc878936b23b2002c034813d0222040c01e80a90612044c0c682ff922a30da11dcc43187e06e61ca891482a316542d888a10f86225c3f6889521fa0a9c338850b00da4ffc1c3835b247e43bc878936b23b2002c0348103007a02a40894123817e0e549828915077a1c744938b928227052c3f387b103720bec4f840bf818202fc089867117020d640918b890c1a1b5438e8928824719c45c0897d03f61f2c5bf83830749044e05f80c1022608ec0a882ff00da30542d888970fda20144e18c07122a300a036c377062e1d7c09185230e0a0a6470a92091ba20e740aa866b00d90bfe1b282ff0936225c3f688050daa2faa17fc7e317ea282c603415184760ddc4788e090e0a05cc2868151267e0a6418b839d03fa0bfc38e860d15c508ee1b28377014625f40fd87cb0b62225c45087ed0f862014a218bea822719c456940bf817e044c0608377247e038c28a8a26822703043388bb3145225f40fd8bb5008a2e9205fc881017e03041bb923f01c6145451240bf9102030412f823b0eb20e1c1b28595030616c491f934d2552225444b853f00d21fb422080bf0b2e044a11dc38706ca16541bb85b1247e1ee4954889701c60c2409e87ed277a044428a830f11d208ec2858b37031b0a641ce8523031a1b2417e48e9903a293228ac6bd0f2e1454a1148818182220433889e319660e5498292a927821c7409e818d1921220651580c113c60e5433885950b624c1495488950e3a04f487c818d1102142c80988e8945703044f18671168d278e2ca8377014625f40fd8a1d0b62225c3f68805191a278c6534a2997720e5498293c125521c745d2813d0319289e56481ad261528965b693c1035a2cba474c5950b62225c3f68365030627349548069017e289453040ef8a8e442a060c0c11596030455880c101de0da42ca83bb15e51f5e1dd8c3c8c7f18fc61f40ef95f203063eb80c1170a2e1c1b380ef1705030647483650fae16ac0d88a1d018123a657087d78b2a162c2ca85b1112e440c3f6836511d21f5c3b64a258eb211024abc31705324aa44e6813d01c64b5c413833919dd23a65b585950b6222843e1889510fa255c5a28a1d16f23eec47449578646255c11d860f0bce2cd250ec36b064235ea50ac3e11d1d283e2ca85b1112e060c3ab83690776110422e490f979a2dec5e88369121e0eea2f3c2990572179c29744e586ee13948cf49f78a2e2f4a4fac38f0b8527b64fa89ed03520e3a4fac1a917f927b60d489d397f225dc5e343d5993222041ea49d1871a05149544803a7822d1a2c8c591091230241c78c0d0e3a200a4e7c1450acd1ed614187b50dc1048e14c8dd104fa048a4dfc07d1ca909f60c4827c93330e7414c818d1ba248c40fe852324123854373803500db01b40fc45c38b862d1225ac4b516a9260e22284cb22b926064e98b3a92f74d3498289cd21d64aa2399c6bd0afe169c8d5872d0e6605844e4849f0e1e0f8c8ac430783fa0c1a4b9c5910f96223c5f645e7827a179a494c2b916fd243e2c88bca8f97163c3e548f18bc2178c47844f589ea2b8246fcec5112d1ade20a90928413156c9ab40fb8d760dd444f827f050a1adc07d870f041122ae7e685132111227e1a38a1503d521e61bb86931c121614385870502e6143436e865d0575207618a8f808d9307f442745078a0e2d92134c9990a65072611692ba812300bc04881c904d118569e08c34877b4f045c641c983d20ef430a81a9006e0b740e4469d900a274230ac037077a06a428b80738722165430a869d018e4aa498c93c1027a1c740398ae8818f1654063469d87224aa498c93c1027a1c740398ab68c2b2bec0638ac8877b0ef401b81a9155e2b2c2ecc60115c10ef623081a90a2e00dc14988970fda4bda149d3f30b6109a60f48269012223d4149897b16b90a4e2ca81a9284e1764268857f0a820ef4149843723b517660d49427006e17641c889cd01da0ccc4df8b5e8bb316542c5cac7158225dc5584507896e2d3a1dec265159109a60488ad711ea09a401b8959159616c41b388970776440c56d940d09a2150409983bc89eb2b2c56d894512ed09a6a138ae081832b6c9f983ba812300bc1348091018207a2198c5950b622254463931281831e1c060923b072216542ec87b905164c4c187880115d109268ad82488183145c30a40918122030413481e9066213d40f4850705ba137c1c88bb114ae1172283c2dd069232ba27ac34909be0e446548a55175e11761b48595139a243c9544331869204cc2a084d10b061e1c62793e7046e2cec4db8b47118e2362060c09103d209a428380c10b2a0cc43ab83910b2a060c4e692a90b6203b444b87ed17620da427a844107c10cc66528983175d0306283859508ba162c06085b1112a43f48e08cae81831a5428b8391139a03b465685950b62225c3f6889521f243f41c889cd01da03941b98bb114ae32c449480c1062e0cc44fa88ab04b1162e1c88595139a16c407688970fda162a22ecca90a2e1172283c5070f0e16542e1caeb12ee2cfa283cb45259a145c09586110b120dd41c88b472782141c59344f5a1ca237c43c86fb06d213d41dd85c326410246048802e860b0a2c578429396ca0f0c5bc4091860a0a4c0f480910c290cce0768b648123) (ReplayFast.packedGroup 6 0x2be205fc391088a4aa444b814522062cd48728b2e80e70a9c0058091020a02fc0fd8073138e2b8a039c0bf03f60a9c005810506620a9c0058105012202fc0fd83910316509c039891516b902fe1bb818b054e002c04880bf088a225444b90f90fda272c57180a325ed02fe153800b020a0244036c391139a4aa40768145165900f62228897257e2caa005c1a30746002c09985ab007a04d40d8403d83e6068c01e802f0482044c19180db001604cc5578c4f06b2163c2d88897114201b488187c307421af4a21849517e633dc4ea403d84fa002c06d81a3022613442a08323074604cc2d58583189e341c05f93e70e1e1c1c331823702e61ea401e86e112b2246213ec9dd034509060d183a32341068e06d800b02660c8c120829104fa044c017858f05262e045fe8c4f026a0d9c5f485b12782225c8a2910307421af488f81a309290a4e06d81a9155d0a46120832301b60a44017858f0b622b845698897143a0dac31c8299267d0a460c584e48483090406d8aaf03522b4a13ecb7b03522f1a120c68d00160d24268854101b604cc120857f0e662b8421b88eb15a2404c571424183e6002c1a480db0bb22b5a0f9c0db1595068e37a89d4827f236447190fd0f8204fa0c6c7ed01f504fe0d280fba1fa1d5c0c181a703760f8206dc0db005e03ec222412393a22cd207dc18d070e04fc06d802f001604cc09a83750646044c2ca8895112e43f48818951034e038c35d8123104e1cfc90b80fb067e212437a8948831b036c11d813f01b600bc0058133026a06a444a90fd24fd036e005813f189e04cc0d485830646044c2ca85ab0a8213444458d07017e063402a870f0e0e036c91593e7027a08b435d80fb104e198c05383810f520bdc0d284b121fa22542da413f8b561b9432c813f0b2a225444b90fd220609040178951034607cc59341a38646068a0f9c3230226002c099836b143a07cc5bc940d048f1bd49798b36848304fc2d581b1001613442a08897220622541918113026628740f98b79110e503437a88cc83e70e641b590f921fa34dc01581f3024508ee222802e827f165409f85b083e343e48098ae8827f0c8c2ca889521fa43e409f802f03e2068e14c839d03de35446e882fd240e00c409e822d1ef6068a0f8c9510c7e2874a0d8c36827f225487c8113054e002c34681f1027e2874575413f89be2ba444b87ed112a43e487e8595071a404c0d281a713e22e54034813f048107c66208c35143a4ce20c6cc4f0b060c8c099854109a202fc0be80a527cd04d61ba8323026a00d49044123913e1c1c4ea411380161394627870d02660c8c08985cf13aa0cfc14e8a071c4e0b5a081cbf3182e1464609406d912a43e4571851915a100f644b9103249602fc56b400b807a01b4081800b02560dd4191818d02462f145f98bef06b20eeca16897317e9048e01e810300da048c2d893f30b1a0e8c187859082470e8c218889680db002c3af8135024600bc2c7803d025618442c4810307460dd42d585b1112a228487c87c300da05440f887e3122a2fd20f8c51903e22f4a09ac32306ea0a646a8827d1ba204d40184123820600f4346897d15a2048c0f8884710d20a4a0f8c3592885048e9e089f68207040c01e89ed0015040e01e800b02560dd42d585890c2206a45fc832302062fec222889510fa179c5f493c117fe01b40a841038d1a2fa49e0897d17fd01b61ba80a30d26353470488790e0a1b3c23985a90a1a4bec15d84dd233a1aea01ec00b064601b4017812b06ea040c249803d0b0e048c0ce83a10d7a028c24a834713aa33bc37a82b90b2a16c444b9103129100f60f88123007a01b4005802f0206124c1c38595025616c44ab88971656496c59a41f1801604ac1ba8151024701b4005802f0206124c1c383230b2a04ac1ba85b12552225409e90f9133217d459b4103801606a4036802f0b2a04ac1ba85b1112a43f443e89510246040c05181518c22145474b921482470c8c1ea81ad0bce32ca065cb7916ba25a49cd406d8d1a00f40368359070e165400585b1247e4aa43dc889700d2440c0658011166a03461598b2e8197225c432889521f243f4153868d06b20e1c966850b025618444be80bd00222cdc59682fb005608e40f8846f01a22caa036c595001606a42e1800b00da06a4593897d0352200a01ec00b048e00bc0918595025616c444a889721fa440c4a880cb070e00f44ab823a8197091c005802f02a2032a123c123001604ac1ba8323048e00f42d38489247e33bc0718347104d00f62ca803d0b6206b444b861522060d7429f823a848f002c0d48aea8247002c1ba8247005e048c1c3923f2552038c09e81450a2a207417f41238246032a123c06d15d225f42ca85b1112a43e48098afa819706a46218d8f035a30ba05fd2cd02560dd467f8587033a032c06888bf017d08ee61a82b31865063614c8cef057105460058103024706a401789d1185e0a4446a41138646076c9cf41038b2a002c0d485c2818318440a780d1017f02640be403d98aa315c3dd83ba8017030405f800b16f600f45e9867112fa07ec5e387cb178a49144ed403d817e002c0608671178e0e249e08915178a01b45e7400b817e03040058123172a25f40fd8b9313a22e32005c6710b2a0ddc2d8889521fa002c35e879712fa07ec35582470c8619443da863e8017))) (q (ReplayFast.packedGroup 6 0x2d92015c0bf01d600ac005814b033a211c434897f163506761c383590516510c0f48b1312fa07bc4bd8b2482a32c8c3328b1a817f00ac0058151159e2b8405f831105161bf4566872b111e2b420a8c0eb0056002c56781510516463c566897d15c50546423886912fe2b62075c19d0022002c0a58b18805700bc01580eb06b2002c0a88387037a2c8c41f8444837b163c3ad41518056002c567807188da2b82015c02b00e2002c01781510296274407b8b1282a300ac8cf812d00e20044928837d02a103ae008800b037a07040758c02838306f4008800b13b22c643548b5a837b004498e802b233e0044096837d02a201c20cec01115ad00ae015802e81d721bc65d402b802203ac015800b033a052c1c3859500160a4c91f92a90b62038c09e8145112e440c4438a0d18e506761c3859506b216c43dc889722060c4464082b318f903ae01580eb0526052e1c3859506b21d6a075d19f06fa01c400585de805700bc005919f002201c42c785b1112e226445091030f7a1f0c015828b01d62f9c6088be1011e4cec1d08bf30e3a0c740f786bd250d03ae005858906fa2b3c047925110fe2b42038c00b005e0ef448e8ae28057221c6b6870117c900468cf800b002200ac0388bc7184a16540a58c4106c603ac017819d0fad052e01581bd233d01c6005919f005601c40ce81bd002227d2038c23b005600448cf800b112e440c0de8071029506762d381bd0ec206142a08d071116388c1f2923308b61a1a038cb15168a01c41af8d0b223d052e01780eb80160044015919f037a2c54060c46d168900ae008802a814719a4357880f118500ae8458b470b622b4c44a90fd21f23a3c31e9013027a1c7459380db128500460088acb0b2a0e1c2d8800b123e2b9a008c011233e161c00580c1025a00ac2d381c10fba341c734854109a2222c0ce9233066a25543ca402b8022028c2ca919f005e16c41c3859503060d640058895112e228401590fd22061f0c3ab90ef034e25448f68d6d28020a2c09e80e304720c243fb82ab16263e040f440c18022028c8cf86590016225c01591030ece20a2015c387001622843e19419037a2c8a008c0a3233e002c060835907aa03ac09685411cd20044a16802a81d70e1c2ca80eb11b2238c47288690f8616cca0083bb057629aa075c767285a2182060c0a306b2467c00580eb025a052c2a08e690022072c420940105160c240968e690a8216d41178507233a0302117ca6b0b6a12dc2838b03045e186a0e5c12d1cd21504008802b070e0d642e6926b0daa072c596831d103d072e15d85b480572d9c15e8b5080230e1c1ac88951142004487e90f90f8643bca00828b077604f418485cd02fa49ac4c5802b15fd052e051802f00160ef2075c0a306b2002c1ea850b01d6196445087c314d65002075c00b0cb20e1c1ac88951132228400887c3077603ac8c78b1c81d716541c390fd034e43e435f84a3275e060c1ac87590376039c075940121de20ec26784cd02961f9c3d886a707a2072c8c782fb0e921d2c11c861287ab00bc1dec83d088a22843e190f9070e506c1ddd41916490e9e2238444817f2b84a168ae28147467c051800b159e2b6457084f5108a0ca456a40a38016467c1be80a312b22b3c05f8ae2874b0cd487f4349869216c21b7c9af246a3f7a1a4d12d112d0a7e1ca839118c905360a6829e868f2eac9b48ba883bb25140ee93b725ed0cfe0618ae886631fac3f682bb25250bfe33e8551110d0bde4538116857743f487c86308523062414842b9872203b425b8688853b0e1c2ca875a85270a2c0f4413b870e247a085c13b030e042a148c57f0aea116c16f427d8fda286a120c7e1164d08de2a6836e83e7239c5ae419395922ad43f08ab88227002c5738b1b163223ec59141059dbe1fb444b8553110503a658084db1679036e18e9394817f18ec8c740918a3243cc047407383d619da00ac4b915ad002e03982a700160054082828b15a60a9c005801501221114082889521f2363447a8ae280e7002c00a807324a22f1a039c015054e002c0488445020a225487c8d8d11ea2f4a00ac0db017e0a9c0058105072201cc048858f0b624aa444b8145220600541ba80e905162d145938935281903a65748aeb15f218d49794015854e002c048858f0b62225c3f6810507224aa40a08895139a03a407280ed01b602fc03984df02260e441538b911efe03ec0c9819513d60052089c28b074d036e153800b0122163c2d88897220604141c889cd01da0dac03981a9017e137c06d92f30dea044ca068b6482272be4558890308b9036e1c892a9028a2cd406d891b08b902fe03980bf054e002c048810502260a2c4e88351164d044e03982a7001602444e8835115d102fe40c8073854e002c048858f03e6044c0399251017d01ce153800b0122163c03981f3022606a45c28b7b12ee2e1a0f9c1f30226002c94d41f3854e002c048811300e604140d48321088a225487c8d8d01e62e22089c2a7001604140898391139a03b40d1caf105162cf2089c2a70016041403981a9072227340768abe81b70e449548145156d02fe4e98bfc80e7062c153800b0122163c03980bf121e0d9456d83bb15c102fe03982a7001602442c78105072202fc14c831701b611149548897027a1fb49de828b0222170c1b589a281b7111444b8af32712) (q (ReplayFast.packedGroup 6 0x7360ff81cc84930ccc587423b8b0632f211cc4872575073601b81cc845f1f6c57f41ff86da40120f8c0bd0e35077619b9404813725440a2818306ae0c2c14a809a839b0e6c3d2837110aa1a5443a8559134e26e20e5c93718ca0e2c64c41c7912e22840e387ed0f863b7c0478c9c838f0d8444b916b114107064e88a0f18e506fe1c281bc833b0d840de418d831a210a0cdc391141d00ae2c9802a82a31dd4a0c413585220b7a08dc57f1211045e2cf83f480871594021411386ae20ca086c12b026903ae3cb845481cf0e1c14f40e1a84e0baa065c187037d031e08682a481370e2c13040438aba19ea01ec40912c500563b186f88023002c00a80110352026c01e8af9159616540218ae7223a238c3e0886912d6248201ec015007a2bba04dc01106e2026c2c080c70f3645444928703073603840b486b902a21e3a063c0c700220dc400a803d15f61e945788aef078625fc572889503e20c6c75c40c7802200f40d481dc807b00f406380430136005457c8aed098210d2063c043013615fc00a80c7007a00bc2688541019616542d88897086e2be2065c00b17862f444228bca818f111444b9103002a00f457c876b01d501a676481168087005400881a9156100f6a138010802b004404d8015008601a401e80e70a9a002c063802f09a2032c40389610b4e09242f440cb8b2a032c089860103362012089cb1912660bdc5ad40c7822611b40638b5a807b026c00a804300d200442c087a5270a19e401e8371001600bc00e811b033a031c5a9419d91660f0c58c8b05073247d48028b2a82372d744598b66807b11144e880c7112a00f487c80f728362d72034c01500860d94005809b01ce0044a1381a9046e1a3c08d811100d1066e2ca8b6506622de208dc54d12de39942698712808700540088043023606a42ca8abd0cca2afa08dc04306ce026c073854d002206a411b84c108561a3c34188e310d2046c3cf89a90475046e04d80e70982010c1b3854d0856238c43488d9002206a411b868f0ece00542ca800b0b6611140178e2f239e43e42ca8ac9057618f450881550e3a0c6c0ff4043802206a456380110136039c1b887a50b021ddc9c287030e121a04053811b0d72010c0a8c6510bd1046e00880150352002c3d2837115922ad4132835f0732438c8028ab681cf005404d80110016039c08d8595162e05445a78601223a1bf42368b4911b2238c67d802f10d204442a084d10b663f7c4d78b4b0e260aec2f98b510f3e26a20a8c7a5284e16049c28b490cf222cc5a5411b802a039c04d80110016046c0a8879f0c0216541b280690b62044444b87ed2206502488e940d0eda02f458c8b1b141e1bd433c82b9071a12440f48b1307c6272445c41518b2a0d245928395141d046e00a80e706ca026c008832501c201a4088811b16f22d9415c8b0f100e100c01781ef0245046e2ca85b1112a43e431e871d0b2a16c444a90fd072a4f0448a8e8f166a00bc09e831b0a8214dc4c5817c81cf039c00a800b002206a42ca811b112e440c3b58ab48237256c2d940e7802206a456380e180220c9404d800b0b560dc43d294270b021ddc9c2870302d219747a0819b098d019e35181cc802b026c00a854d002206a40058067064a198c052821f0f6611442608ae1254e2b6417f8ad680cf026c00a854d0022002c1b887a50b021ddc9c2870302d2196c19285e9014a194c033821e802b00440a88ad5002a509c570884515b1005600881a901c22b543cf85ab01ba4a9c00a894c81c32b540058acf01ce0044192809b03520dc43d294270b020ed406e92a7002a1ddc9c28f731ed213cc0bb86d301c1039e570876b11c621a44ac895d0b65026e04d8af3002206a4073809b01d616542d888970fda3b7c558410586c2046a073cacb013700440d4800b0022039c56d8b1d0136509c5b5876b08da236401790fd020a21b440389708137165425a87ed112e026c2d941058b2a236447190fd21f221a461c937d0b6612745af40e7802206a4073800b020a06749b488e30f8207042ca8edf0b1507069b488e30f8226d20cecacf0b2a0672082cb23020a2b1a0cec9771645039e00881a9033a039c1af8011284e1e941b8811b157a2afc16e900f15650676008942703b9039e00894270016039a0a8c00b159d046e08d806881cf039c55a4115a8362c92073cacf018e2c62070c2a1261a224205fc0bf0486512a05fc5b7201101a62ca88df0b6100ae69b92a2802300ac5758151233e0044096858300562b4c2ca85b1112a225c87e90f910ca440c4db837d0c2202f4034802f11160f1c0708b3c80d327440ce4011805627d40a8800b233e00ac00880bf00ae05fc1c781c10a8e0e3c2d8889521fa2b4c58a8b3f00d22d1c4be894280d316c444b8877022a248c44a90fd072a4d347478c39260a1c84034871f167a1a9407381c7079a3fa20e0c5b1112e21dc58a8b3f16721bfc25c83c909d624142aa41158dfe133c08a84e8817f00ac05f85c3005602fc2d8889521f243f4017919f0b120df45698951033b506c5938b4710fe250a0a8c01100562cea0a5c61d0e2504ee84387b3202902fe2c7859517f500ae0a880bf0056067409d814a833b00ac075415180560044577414b92fe2bc2075c00b15cd02fe565802b801603ac05f85950056054448b8843108e440c434888712fe) (ReplayFast.packedGroup 6 0x4408181a9012e00da081c0110352002c03380c105320a2c0168af6806f00dc073c06700160d74072cadf1666037e2cd830f139d00de0d4800b00ce030401b80cb80162dd49c88b688183002c590409780162b7c0228b3281274da45b44091a39605a2029c40b012500460d5800b15be002c029801117be0d8c586831100e3277c5b1406d8e46284a033c00b1685014e005805303562c32029c1ab00162dd4005801100a61f845bb40538016110c01bc28b15ed00ae3d188bc802306a400581ab1685002e008800b012e037c0334011812e00440e6803700da038402980c1005606e45f3406d80a60734015891d1629014e015806d164900de0158071156900ae029802b012e01b400881cd006e089c0488445112a43e406580e50732030469b810281cb073423681cd088a225487c80cb0a3222843e1918f192d032e04881cd088a225487c90fd002200dc03680cb0182327c4a881028197073422288a10f8611b40368cb7011e327a048c1cd0b1e025c008822700e2032c04883990b62225487c8d370a322dfa048c0cb039a01c42368bb701222eaa065c1cd0b1e01c40368bad0b62225445090fd0f86254404791448183025c3c3836d06561112015c0c1012e0e740298011039a089c1b680cb088a225c76680e500562b82072c06d16f1032e0e6846d00e22b1a060c0cb00a607343f080c08197014c0e6806d08da2de2029c09700220734065801100a6215c0e6807100da064a065c445112e1fb443980bd0f6d019e038919e80a701c404b829100a600bc2c785b1112a225c87c87ed2206019c28c801101960e249a686a32362071c1a340cb812e014c0388291005e163c2d888970fda019c0088227112a43e428c910300da03941cc80cb06da0d1c69b8ecd02050396038826081971fb40338071012e0c6c77781d480cf01c403680e712a5014e07281cd0fc2039403885930b62225c3f6810501ca164c2d881cd112a43e40088097073a089c06587b70bfe014c033877e820b098404b8011044e164c2d88895073234dc46040e580e203940e640d3844e0e743588173044e0e74358913b03fa034c0bd8254819f363c5934071819e01c40d481cd020a1c8c1ef8914820b025c008822706f207340c2806d164a2de45a3811d02561d541a58035198d01c60d480cf039a01c40dc8106819f033c0d4837d0ebe061404b8011039a089c08e8105112a126a082c09700da43f487c8105221a0454567411d812e01b45928ae31366274459b40cf8352073408e810706fa025c008823b0d36089c47b870302e646c424a8381019e363c120411d839a041c1538445112a43e487e837d0b12061404b80110ef6056411385ff277e04140eb89f3014d041e0368b4706ae0a7457141058bea0702073c06d0ece21b2072c06d16da2b2413e8ede812f025c566806d012e2b8c1c98011019f1e1c036891515c5025e0088787019e025c0f4846d161d025e04b80cf020e01b45bc806d00221e1c1c88ac908da283a04bc11d039a00440d480e5019e0de41c8891500da2de45a380970eaa274412340cf81ca033c0e680e710ae0042073c06d020a07a2067c01101ce03943c388572722033c1c8806d15922d1c0ce8b2481cf039c08ec1e900da00440d48787020b2c443f08b0081cf041c072806d002206a43c39391168e2c941ab81be81cb039c072810503d22c2458791751565041607280e7020e01b44368b1115922de4153819a81cf03940738291037200ba073c291005e01b45b68b1116f200441d3844507220de45928897255204ac8818145166e06a42918635168d03962d580e5284e06c40728693284e0a843e386f5002201b43c38cc902220a7c58e8b6d0fc22cfa072c0e501ce07a458481051565039e0738107872216f44e640e78722004434a878700da2db4564810525522c940a288b7166d0396148802f0b120044278877b0dea039403680e7122903962ca806d052216c445087c3005e039c9548141139a062c5b68b5d168e257c5888983053e054407283cf000e1f7c08e40cf888a231c44a409780da11b448a8b2480db041c005806d06e61d842d5809707421af442888db044e44ec34b8685092a033c10388d10ca20b042448559256d025e083800b00da16ac6d881bd03d2025c1c2810700161e1c2c781230f8a16c2091c10700161e1c0de81e903e207ec0918ae083f7041c149800a83e3041c0fd8ae116b60b745b24097820e002c03685ab1b62025a0e0d27f15a5025e083800b00da1e1c2c780970b66225487e822e820f06f40088107054a0704567838703e1070615281c100221af49b380e3020e1e1c2c781bd06f207fc89386790b6248fc44b871917cd07c65918acf141e2ad20e0c1bd03d20a9456781c1247d041e3c3858f037a110c3cb85ef020e1a5443a837b134e0abc2ac85b1156a225c3f682a503e24daa152c1bd00da2c52150cd2500150a7e22284cb08ad06f600881bd0527110c036919e852300dc0084261920e2cfa117c94315a506f60088037005e11b40de41ff844e0e8435e8494837b00440ff8037005e0d5c0de838700e107fe0368b44839b1e1c008406d835207fc036879f039a00420ffc00b0642275a036c06d063e00420e0c0ed163501b603681e90f3e00440ff8787159e0e440e08ab480db1e7c00881ff006e00bc038806d045d))))) (q (q (q (ReplayFast.packedGroup 6 0xa4e0e680c3032d0a468d4932883430a140d04289a4ca2b1a142c3bf00b24412140c65d135500161ac8005075109f634c88ae84df013c93d426ba3660fa4027817c84c3104c797425d883e1ada0dbd01f205a144c7e2419984ba066417881b684bb066412e841b081a3c7a12ecf11082a416a125c7d9252e16b2123c317116908ae1a6822a8483155c42140db83de0e7474780db187108ee265881a845f0e246a242078af610a20ffc05509d907f680e907704de3e1a0a0c52911f215d206dc0e3027a036c17e833707ae0a22086c4c30dc503e603f80f880070d3419d80030cf209aa082c34b006a0b22016c067005a0c3c0eb402d82820a640d8802d021a04120fdc8eb11de21343f691030ffe439450a41f1887e013c95541eb873a1ce4183410989a215ec3af85a311620edc4de85750cda0ee424f82af0b5a192c12e400b801604220f4c00b129d075e0058b3283ab002c58641cd80162d620e3c00b097906fe0058b688373002c56f419d801632820cdc00b15ed065e0058ac4831b002c5b1417f80162dda0b5c3950b42155c47587f90c7a069438e89e482b3153c2e4845082a31a448f3414f87124fea09dc79d238504b60b981eb0509028e3b18765014d024e4908b5281231a5c8ab4081827234b488b404b8b321d640c086210c0243f487c8e8f187218f49be87290a1e20ec05684a3014500ee1c3835b23b2159c0c68840807300e44e240158356005201cc6f5111a1f4c8654015802a00e418e80908073032c01780c9007225e40a88066807300540b2816f0072032c01780810f52169c02585831a0e134401d9266809702043d4801506120324049804a8253002c5a6412188fe3efa025c00b00ce30ac5f8804b0751024e065802f111e0412040c79701020246033800b16422b7c59989f916ed020618e801480af20bc02b90a9083641ca02bc41f2739012e4219103012500560a080392096032c01780150f52169c01c80c900ae012c38a858309a200ec24481048097002c0254057801604b402b404b9a0e012a02bc715009732148234015801600e4065802f02761f449bc861d002a31c40aa88bd00ae05f402580a50102066a02bc00b02764de400a8681019600bc63881550fa218741be85890072065c09693bf0e2e0314375885d275a0c0c18081f5068203f427b401582761f449bc861d0072032c017801502c605b430880570336468c4454057814a005609d87d126f200e4065802f002a015c0aa815d0c22468c0a7888b1f8206e202bd3790d021f44064805706fa1624065802f02fa04b49df80c50a6e01c69358214802b04ec9bc8681117a0df401c80cb005e01c4369865b055e05fc224801502fa02443084015819600bc09d937900e2196c0b4858906fa1a0406286c5087a233c0648185025204840188105045a00541ce81b8812314b4048414f8b4e2444048413b82b2139c01c80cb005e1e5c36886cb0f8e04ec0258163029e082c0cd888b010205ac29b86432106144439292f083374efc38b86e70335053e32d8433087e14dc44590830e621c5a09dc1590da21f1c273837d0072032c017819d027612ec359823b02fa01540a783ea8277056436887c70d961e5c27380c900ae032c017888b0e2e1b9c10a81e3020a22ec09d419d8cc605620a8c00b02a22d8a0acc7970192015c0ac419ba4e214da0acc105042e078c0f7813b80160562091c2d3049500e600580c9019600bc2a0817902ee05c401c819b033a1c546428123078e04ec82941238016150464287150a8e06fc6388123210e3d1420d841121824294366851f117604120dfc00b0a8232140dec715075506760cd803902ee05e4065802f0a8e150425d93790da606720dcc00b021241520cec141001640e48218f0908362d320cdc00b007205c40bb80cb005e151c2a0819b0e2a32140ce83c70016321438a80c9075604ee7dc813b055a03020cec3ab0246421c86f841d1e89066e0bb817900e3032402b821e8073002c0bb816702f2032c01785470a82032403893bb18e2066c10a821f03c649ac36b86d1033a1c546428fc91e0e3f8c81e904f2082018c20a8038833b002c3cb81588337002c02b87b30e2a1ea46428f07206e169c244851f207a10445a6415996422d0c59981090bf105460058bdf13762b7c586814113bd04160058b43020a2bda0a0c00b16420c445a14123801632841888c7a820b0a2c58640c983520322073c00b161a2ddc56f878516c5024e0058b2101262dd2072c975014d03260d5800b01922c845a18b750d522b7a064c00b00ce01c41bc818516422b7c1888b630b3e110c47b8b770dea17fc3db81c50c4a032415a80d3166501c60058b4316420c441ab8adf161a002c1c28070819706a4008c1050356032c01b8011021a039a065c10503560044033810d001606ac3b3875f01962bdc1ac80e4819704140d58011030a443404b80ca820b06ac082411d8b36060c3ab8a00820b002c59081a90016041408e8c7100162ccc3938750823b041437e80670016004456f83110b360e1c08a8b770e46434208ac6bd074207bc18e88bb255a0a0439a822d10c607aa082c1050fc2019a048c589030a1f449bc93bf057e0242083c1ef1f4d04160058adf16ea2ddc08287db166504161be858910fe00460d580108207477c49d403780162dd2008c00b161a) (q (ReplayFast.packedGroup 6 0x4e1a0e1c48308ea00d42ba84d70d161ecc160817c820345840dc87a0816b00d402d866724d607e4092851d03d6189c10281c3020229c405a8697006a016c333926b0a3a11d450c915b0846080432982050f660e5c977839f03f6194c09583fb03721ea20fdc88504f907e63298f0083d700d4313805b040a199c93581250a3a070c0808423084a194c780915b0ca6021c98a8197841234c4247853508b2263a080d15b0846109432980870af2120c2c28f01114a1cdc39882f5014e040433986e3032e1ea2080c0790201070e8ad8653010e464a0dfc5270a5a067a092c1bf09de075c01a805b024a02de3338087006202dc00581b90ae906fe93584250402194c007817d006a016c333865324d610940eb8087038606fa0ebc5770015075612782f2837f140c3b881be8387134478041bfa2f613e20dcc653010e214a0d4c4d1254a15d20ccd3bf22ed015e02b8451009506362bd800a830b0fcc025417f80da00ba095c68f02c2028c1724115822a3d3411f8f5e822b08f41218fee80cf267c0b0403786ee00b63d18d4c802b113c12e804a8027112c0cc804a80234f54025400b8016061400a837500220a6408a8317025621240aa81051c2a004c01b8705005a0e740f581f8805b00540088115100205fc0d481b8803b0f2402540138022005408a880102fe0a8400e8067037200b41ae8013045e210438e90fd124e06348e081d48023007403381d70706004401b835d005a002c0e181bf0752210c88181150c6a341a0e1c011006e007403381d7070600b493241a983f6075208ac1150197032c0174197875a0ec41a9412982f6216a00ac0150015012e094804b032d06762d184d10e8211f43e7419784420672094c1af0251012e094819700960d6c581838503522d3c4f3828b162e070c57641a9809604a41d193490351079e3ce85a503cd070e15781d30c662ca2064c24123b1012e0258b51102604a2025c0c915da070c1c4804b169616743c090f90c420ab2025c71d038603241c4875902522bb45a58ad50b3a0a2c0c18b0305562aec310804b05c243f487c802f165230e474787830b46038c251813d0d4644ac41d926b245d070e0e18b4e85271a5c08640c9854a0a9c0e18b4f0712032414942a595aa0acc1528b28856704a458b81ab1576070c5a782af862e12620e1c1c316962b5415283c3165206b458141c382524d2415781ab18622c5c55d838903850abe09487a31442130c157802f0fc22c5a157c54501c10ab655d82ab835604a2152c1290d82065a149c9e71575098686c90cd0e8e436a111c5a1072a43f487c8e8f0f02506c09e871d014200ba07dc35d07120ea442085a10ace210c3f6926513ce03ea110c1af167107a62ad943283bf168c19641cd934a2b5a0d4cb3915da0a2c581419b8e8631720cbc1ab157504b68c4902a822f114c08b411390da27043fd80e6820f31a415f84f9220900161c48004804f0fbc90b802681e70faca2483e881cf2c9c59f8b45157218bc58a40c19146188c28884f908b20faa034c39d020d009e35d812c803b06a4005c1e9032e06e403481d7003a0a9c0138369018205fc00580f2818306c41cd81b1003a0dac08987d4804f01a4013401d80d2075c08a81b10372065c0608361122606fc073801d006d039e0cb81130362045403481b903ae03040738ec9044205fa073c19b03ae030448981bf09a20d840dc854101ce00dc764817f0736169c3c880c1006e1bf448981bf061a4d54300811106de0732073c0c103ae06e400ec581003a05fc00580e70732438a034c1150a1606c408981b9032e07a48e1817f0446030403481df006d04560d88113037200bc08a817f05260304501803706e206e40bf900504c10a4e0bf880904c3363c0eb41158362045447a80c0844706c40898808822b00bc0dc81970fb6075c1118037223a236487e818d238204540ea422383721f6c0eb81b10226077e1b89004822706c40cb81130372077c06041fb878606320efc1e90f3e1e940bf80370303280c03441138226075c0dc81970f3e1e940bf8313006d044e0dc819705aa07a4013879f06d205fc0058ec901e707ec9ac40eb8d22077c38792b081c31e8c29c408f822620c4047401583520052046c1770119025e26080a51f85009e01b80118022009c278885701c206e40cb81bf03aa03ac06080971dbd03ae07080eb04c1009e0cd80270ce206a40cb81b903aa509c0e68805012f1fac87e91c10319009e0cd81d7018206a40cb818106be509c0e683710f4a0c9480781d501e6088c0bf88050eb21fca008c1d700ce00b400887970016009c0cb835b0549009e0bf802d00ce0e0c00a81b90b4218f4426822f11da0c9c1ac883505ce066c13388f703aa1c2c3828026802300b40338097002a00442c4802f10e206e428b819b02fe002c1ac862c812f0a4c15588710b0206fc43a86f5032e019c0eb80970b5e0302155c0670556065a149c067032e0d6c01681d7052606fc42580c1052a0a94200802f0e4e0ba40dc429385261bd40cd8197005a075c0338383055a1eb42d781cd143e0302156c06705570d6c01682a48527066c033819703ae216406e8293056e030401683231ead0a96033817f001608bc150c59d03190a7e05c835284c3002c0734097942e145c0df8097005d097695a825d04c23c7214ec5e50781) (ReplayFast.packedGroup 6 0x167c22988e1028a2c3c2e985ef018904de0059349026e2c045838b0f15fe0e1c35485dd061e0c4a0a2c02f25d206143d5413780164d2425884c3064e0e4408b8b65167a2cb43ab80c9005e166c04d814512a22c6c09b87f9064604443f6937f132903262ee830f01922d7a193cb5316762c1459591c106b60c9687e884128850c8647f80c3022e2bc218fcabd1566045c55f431b96a603b45824315a352427a189c59f007507de0b081f70099075683d81d51e690c362bc924282e3152c0b882cf23ed0ab61569070860f1da435681d583aa427217fd0651e4a075484442fd9fee171c7f642fb840e3d0c2e38f3085ef1fa427d82f58bc20b04010917685e73a0c0e28e9e85e31e648e142ef8b92015a175cf3103d64252173c2e7039207ac78c42e79e46081c83142e5831200c2170c01d05bf132c2fb42dda3fa018216bd0750456431214fc29f0ae90b0e10390748583178c1f1845e857f0d6c1ac8ab0857b0af42bb858303610af68d482bba0f642cc1038f3485730c5410882ce84d7002c2ad81550ab21514299926b001615dc2ad81550ab2151429a818d0b7e15e418b826b0576015c254817d022206bc40082b9053248c4415929b26261ebc3f5898121e2099215dc00b0a8a055412142b98afa002a15bc18509590ad666f91d885670e1c18789de855700542e48f35055607c486642ad9e5a075484842aba122171484e40e582f60392154c4c50015071e0e293010552071a152c4f925390a8e2bb89ad22090a8645590b085373e647bc85131f110a361ad81b884fb234419a916484f73e347c481e31f2509e67c38f8903963e4a13bcf1703923c8213ad06f211e0754795427386e6345a133c9fd0d6a0c6212ec22d044e035a128c5a31c45093e0f483da849b005c9554223844621020ddc7f921fa34a442089e8831f0d6c0c74119898a04620d3c1af001504760c28f8a8233150c0704103861234a2056c6a314c9001e2cd838703060d743ab90e50206047426588d911c604642fb90fd03761f0449f81a70fca02b4003846325c1040e08192d88487156c4528fb707b50906027823907d108ee84c90af039241e211cc57705dd02de2d180b7267908de57f8b11160e2c2497a8b0e838f102c0e3404b8842012a115c41d00950886259804a840f106c02542018832012a0fdc3cb009507c620b804a83d7105402541e38826012a0eac4110095072e207804a8393103402541c5883e012a01ec03d2125067629e819c83730c3c73a4181869e08aa0abc389047504de1c3942e804f10ec01341098f320422021c573008504bea0881ca806f00dc00541278a76002a082c33d0209049630c81f0820f081c0054025804a002a02ec12f00b903fe1b483e081eb16641d940c7865208da05dd2b32842015a05cc6190fd102de2bb85a301421344882864f0a0245dc00b80c0816b09245704087a4ce13442b7405ba2a218243b9403d9fa2144c8654035847e182c133828d104a208c1f680ff07ed009e2a591a8801f194c313805b040a199c01a926b0846003c36e8087016a002c91081b9084a009c8ad803d07de02dc33680a722c2117c11a873101721c1c9d681d503c102de05b8574807b48848b0803d014e11643d08031046208e403c403d846a1cc48e593ad08b6055a007c6530c4e003c00581b900b6488493584250846172c013803c801f02ec00581b90c4e016c91080350cce49ac21280b50402194c0078087040a11649e8916109b22864293813702fa498401c40bb801606e4313805b2442199c93584250846172c0138653010e0fbc01e93d1016f13448b0403d8f3a1b0a013c05b24d6108c2128627004e00f40059221037203d201ec03500b6199c05a8027018e194c043800b037200f412880dd024e041c8b0403d801606e4313805b244200d493584250846172c05a8027018e0fbc0f782010ca6003c04381e3024a08b405d866d22c2029c05b803d242d02de11680bb0ad64f241d090a100b6189c005922107de023c05b815d01421c743d181c303f206042fc81c5168902de281817d0ede04f40e181f9016e2d1459381c59d922d1a092c00b0372189c02d9221006a199c05a8027018e0fbc043803109aa04069d18574818f194c043848708ea120c0e4800b020200c205bc3870be22cd44f38ab6804f009c047c1ab0015009e01380350c4e016c102866724d6080405b827904ea1094329800f010e031c160817d0016023c2939160818f09e413a81ef006a016c333862703c209341a980c70016023e3339221037212143208574804f00d4313805b040a199c9358201016a07bc05b827904ea1a8c21184250ca6003c04381e3038a002c91081b90b9606ac0d788130f460b5c8b084d70aea07ac09e815d024a10241f78027279e070c37a8d3f03f22d1c0478b3683d7135c01a817d0a6a0b0438e86ef06a60d540e181eb164a2c4c58a86c1156907e60058b23164a05ac55a41eb830217e48718b4683032cd455b891b03022cda0e1cad3155e2b3c57087e313cd049602d926b07ba189c10280b5016e09e413a8425010e4aec00580310c560b5c20491af05460b0c38a40b788461b7205ad26b0846081405a827b0dba194c78081250a3a120c05a827304ee00d402d866724d6109410086270ca6003c0df81c30ac602dc0f581e1049e26120f5c29b0582))) (q (ReplayFast.packedGroup 6 0x80c18180e119dd03be2a285a3062e0554099933d1316091a04dc1af0a8a1ce43988801062e0a640aa809b11361c941a1834501de042409980b6821301142a2871d19de04b407b93a7095205b417740f7822206ac2a285a303b6074c053816d05de1b2c368867725364c4c2b587af109a1fac1248db304c903be18b8e0281371cc439c80450a8a0c5c14c815501360aa40778663014a04cc0ac8015001e4a74165409ba59a0a6425281f50062062417c87310e7201142a285a3062e00041358607053e08c42688525050233bc096816d002101163d1809a804b00940d38b3a804b2b5c012808f157a03dc58c800b008a2d6c3608b2b035a2c149a49284808b00940478abd15ae03dc58c86c1165606b41579288804b023c55e83a301ee2c6456b800b16ba01141cf802516b6204c5828b53238206ec98e404596ba023c55e8045165503de00580f703562af207bcad7034e2cec1c3800b13ce2d6c07b8b5505b6047c4898b5d005e0bc459540f795ae069c59d838713ce2d6c00580ff16ba011407b8b2a808b069c59d82d515ae0314005879d0efa04745ad9349090204242a5802f008a2d5208ec1a71676002c4098b0515ae0e44062879d00160c3c9328b5511a61d0401740919e46152c2e29091038a0b9c08e909f23124c6c02a8f631fee024411e8006823b3c8c0e2831505cd03a612b800681b319e46af80bd0fca1fd447287ed10861fbc3de87eb21f204e411481d3080a0dcc46b82ed06d2062c00582af251a1bd416882cb0222014418480d9023a04bc08c818f01d104762d2879d0f221d4c1494119968e510c59b4109800e002c0d5811d02120c3c1c187ad001615142d184e10c1e210c3f6838300162d6c2ee85570969042600585450b46138400383a3035604741c1811901c204240f98ae316ce51349b5859f0fd64c4c87e81a5140a04f407186bb050649ac13441098016151407081090a2e031456d8913159d04760058545166e002c08e8b3509020314568411d801618043bc8b2a800f002c003802f034e2bac08b81ab15620afc08e8af302522bec3cc8af925b245d44728ae70f8620043078ae88253002c56586c105b62ba4573812915ca1e8c57c875d25b104a60d68aca823b045c00587a3000e00bc0d38aeb001606ac55882bf023a2bec57c816b1595047600581090e8a2be457485571019045e0058007005e047457981a715d6045c57c923b03562ac4565816b0aae2bec42191c328862ba208ec1a715d6045c57c923b000e00bc00592d9220606ac558811d15f6470c57483830bb904761c485dd22ea2ba45738acb035a19345724117834e001c017808f1562045c579800b0af62bac2d185450b962b2c08e80c515f50476005854515960b6c3608ae715d2454c0838a230e0a05a208bcaeb0016212c573810915962bec07fc223231d001e00381a715d5001e005811715ce04a457c923b01fe1694565859b070e047457481ab062e2ac4003813f15e64a3437a8d6303b61e7413340ff95f62b2c9b788ef0ffe23ac3f6812915f210e41c487230b32045c481800b03562ac40d280ff109904a608b8ae700160ddc0948ae911e62bec3ac859926de23ac565818306a22bcc26581571b6e20b42508af082532b2c08ec00b141206ac558411780160c440d5811715d21c9c14a82e91595045e5588acb070e279c3f0811f15f22bec07b8af28207002c0d78aeb15de2bc422984b101da07cc2ce810315d22b2c25388ff073a1bdc0f7822d1ce209fc35180e326622812081c00b035e03ac57540ed818a0732075c2bf0371037e49c8ba281a30cfc55b40c5818a0326409800a818b002c0d5803a813715ec25f403b834e002c2d284c30f3a0aa4258803b0d461e4c3c68319066a0d0404d80c5269203ac0648943167a2ae45a287f90ffa0da43f687bf032a03b405e802f0ba61cb409440c981d6002c2d2879d00761a8c3c683190f260cd426181a70682026c0629349055212c40648b65158e47043fc87fd0fda1efc9b580ed017a00bc0a8894b10b50326075800b0b4a1e7401d86a30f1a0c643c983350986069c1a0809b018a060c15484b10eae03245968ab70b3e114c8e087f90ffa1fb4881882d0f7e43c49b584c901da044405e802f04a615148c28fdd01a103261ae800b0b4a1e743c9838101be00bc15980c9157d037e1ae80de81db166c0768453056d03ae00585a50f3a00ec351878d06321e4c19a84c3034e0d041c0809b018a4d242b482a915662c0457f8b0f06b603ac8788111064a2c1c2cf8aff0ec20694974813d0a8a02dc2ee8b0881d7096c57f40c5834e002c261879d096203ac0628ab3160e23fc572845326d623843f88b0f10ce15ec99540eb92861d3c4c040c5857e03141458ab0818b0c1420382b315d1026e5a98b3b160a2af459591c10ff21fb49448b3b26922d6c3ab87e5017a054412c91170d0a2c6424f809b005d00ee0d3800b01fa1694261879d05520314133813b063213f4131802f0e3a00ec5a9831b023900ee2cd84b109860c7c1548137269203ac08b8453030a2c0458784ab07b20b84435803b02062bf2075c2a9167a2d941ec82e116362d7c09980ea826f12c4261831f06425132062c4b10016130c18f81a7064e04dc190944d0b7e031408b81a2818b002c3ce85a50f260cd43c684b10552130c1938b0715ca) (q (ReplayFast.packedGroup 6 0x40df411384461b4413582310ac10406331806701360014055c015001f003c10e40a38136088c00c826f0a4e0402033c09b00ae1b4433182ba800b02ac331809b02ea059405582d10446015c00a861f07fe028c00293cd02c22f2403340058646026c0ba80570c3e02ac0b282d101c205bc18481a7011e088c18e800502f6135c16a8535053e31a428e83ef02764834468827d06aa1a8c089400580ae187c00a80e126061a841e2814b0cde08d400281bb0dc10016070837f2606088c39e85350ada0e04012886d000e039c3d68005158d02ae0b2816f02ea026c02182910252005402b80e1044604ac0eb80a109a208d402383f90c9e1c1c05584f88257015c094801504464624957918d08ea04ac32982188523026c0ba82230da21b14135823105220aea16cd0af1e66081c83c42d584464b22168c3fd1d0d0b2e06e80b121e90b1611184f88583193c93c8038840340ec81f81c92069041e083906520b2078c8394107820e42240e590a8820f072410090928017041c00540ff81fe002a048c09100150afe186800a82e305c400542bda2a6002a15bcff300150ace17d800a855b0bf4005424f849e002a133c26700150aae1ed800a847308e400542418482002a151cfdd00150946128800a853f0a8c0054027804e002a05bc0b7001500b6016800a852b1cbc00541e783ce002a0f4c1e9001503ce079800a81c3038400541a18342002a0efc1df0015092e125800a821b0434005416b82d6002a015c02b00150a4e356800a850f224c005426384c6002a050c0a100150a162a4800a84ff1de4005426b8e82002a12dc2d900150966315800a84930efc00542478902002a121d44d001508d6882800a84631384005422d98ce002a114d3490015088e2d1800a843f14f400541f58a96002a0f7c54f0015076e3d1800a83771e7400541b98b4a002a0d8c7a7001506be261800a835b172c00541ab8b92002a0d2c5c10015068e2df800a833b16ec00541978af2002a05cc00b0b9202e2091c645024504567b085fd0c4e187c7fa811508d200320cac00b02ee3abc0b1817520923ac402780a507d64aac050874d21ae4acc84d81e3216216e423884f88317062c0ca8f2b04023ce20cac22b040e42d20c7c5e12555062e83f8f17038a41ba067c0cf168d05a62e3800a82b317140054011889a00420a2c00b0b8e04fe005801509620aaa09dc21922b6005208ec01709d904467a190bd03d6428a083c4d907b503de003869d004903063318042801f003c10f4051817e010457740438016010c2e48050808703dc005854100a2010c0aa80a1286a0a141df873924d604ec8bb943f00420304238800104a103061df9105050a168c00080c081ef010c11a8155001615140838175023a262c29b873901ee2502085d0792132072c864410780a212c40aa8545020e0c7408582ab060e09bc98d410ba4d6266c8bb410780a21514047804302aa005c085811102de008c2af84b1020e02e4155944f24d622b2083c0fd020e470c98d830724d61b3400f8b1116122c3c5668d9304c9042e2a28155027d03de0b48ff281733cd4356822b219901460aa8051034e002c2d1854503561d040ef824f0b961ce47db857904d645dc15e8017004603cc02b405180a2026e2a2800a80a301440aa80b900d350d4005405182aa02e429b80f7002a1b443658001008608d40a2816f011e0a0403481a70362168c1ed85c10ad619dc19c809b021609bc02890ed026d05160aa80f7027f0c740be40f782aa02e4021823502ea027c04c800b286a0f6c08e84d901ee00c2084d04503c640ea07bc7a301de3d5407b81e323ee432207bd03b21321d3484940ef8d961b4403c82808173055405c8175131502e60aa926b01720c7418140b9a4d602e49f040c1a3660fac16084fa8173149439c917705a614ac39b871d24d6002c2e081ab0d96000402182350da20a0c05c8661014e22a400b931b0f4606bc021823502aa029c33a831d050e05f407b80228173055428183bf02de02e430c943f090a065a021c1550086000400585a30a8a172408480a101de4cf439887391f6e45dc00b80c10f463af2060c057018204a61798cf28213010c00587a30086002c2e481ab0a8a168c00081550e2a49e4094816d24e204241ed853706760dcc2b584d711960a94495813d81ba04de020802482531c5418b8043001617240d5854502aa05f4359805702522632022c2e70559010e00581550b46151409b80430aee1d04934933d0e621ce493591770042005c09d817d026617ec02287130bc650fc0008a190986117a09dc4d10b46055493485770a8a0c5c1d7816f033a08e2021c31d026e15142d1815502fa06ac359813b0022015c93585bf06061ce48bb802100460b146d48343068a286402191550bc6138422f413b827604a4369824e825349ac8be86450606008c3988129095104ee2d1813b24d645f4181802322a612a209dc6170a6e14cc39884a90ab6016a09bc5450b46055412185cb02ea262c29b94350e6204ec09b87890da6016a09bc13b02aa15140ba898b0a6e1ce43989435238604a40b4804508f60cdc09b413b82aa15140ba898b0a6e1ce4a1a91c322aa12a438a85e30c3a0a6409bc52f127904a61bb8044823b0c5c0b68523059e0cd410185d482130c5c14c80ef0a8a055412392090b92) (ReplayFast.packedGroup 6 0x11c4058406180f606bc01f907d0c8a03cc030407b807e0274030800900f641f432280a901e741a411682c281531b5c842407b8366088c09080f30032005c8bb807b0bc20f9c27c81a0813b3aec72586191111018601f8f131e6e18643228061013a0faa030c1970c8a186467e8009284245f493582d30446005c7828efd2556087c128847108ee3ca40d68efb0d9602a42eb8f3c807f0184789803f1e6104f631182c707d6006400b81b300f60b12037c64f265a04848bb801701e500fe09e821f121a04f410f91891e0618142908eff0a3e003428d822319fa00242428efb24d600fc782806f1022460c0e882a70e8e3cfc93b8198827b05242798f3f0fb21d1c006406180c204f2090c2f7236501860e2814b215601843e4902904e24cb40d983d31fa6003423f8f9500de0b747b64061838a052c8558ea50012088c03081d709a215d423882f513dd0186486926b205204847b682230a163a94004819708e215d450c8527001a3f4c171806f102a205c9209259281601847d98f9500b2063c1694149a2f20524923414b813607d4116917902931784126414383ea026c47e413d838a195c16b815920d104de13a8277040e07ac830412ba13e0714791411d9f02516c08e40c181823d92094c35b1c990426084903e823b3e040a18302823342cc79a81eb2139043e0c384d50909040e36890b28203075c0cb8fbe81db3d947ad81c91eb9037e9359271043103564d091bd021d023604686d101a902360b481ab01be023400592b2811b023402b40df83560014a1040d5835605a4083892f028903067ae81e31ed50286032818521110236046811d22f9023603981b30002134411181d7025215d417a83eb0fd2005c0954073a3520f9c04a83e90bc2027400a406584420092028c04d04fe027c10580a10d9601440178073011a38e4141908900ca3e0c58340a184fe065c0d68223005e01cc046909c813f065c246848b0da215940d6408d839206140cb804d02ea058c0b6820105423ebc321873f0e761e2c37684ff04760ae427182b1190501ce026905920f61b2c368848d041638e4141906503fa05247c340518016013617f804d1e1e072478e404d85fe07ac10390588083029c0b98072803b095c028400b801602940218099013e058c04d822304fe06bc058801d255617848bb8268803b001400580a502c6026c111892b011a14ca005c041035602940218099013e058c04d8223003a198432e86d30d9a45dc0058269006201e44b2401d803a01040d181ab013605b4052809f01e6028c021809902c605d404780c10ebe08a406e8f7301da01340509177277e00e2026c229044614dc1348fc10ca201343b940c1813605b4052809f01e6028c00e8715008206ac4a040a18346029404c809f014203041728a18818315ac04640a189b2023200ec041013605b4052809f01e605d40478025003a0a4c0d590d308d63dcc4b680dc8103072c866401d804a01040d5809b02da029404f80f30146010c04c816302ea023c0d386d30102037400e80c51ee607cc068810301862ae40758abe803b037456d81cd003a3d6a040c09b0d22073c0e983730102344416481b5130d0106002809b02da029404f80f3014605d404780250142038402080dd12da1c548fb907908ca433a050c09b02da028c05090648163069c03340a1811e029400e8ac108c2026c05080dd15e6030c7b240a1814a010c597808f000a026c05882570142450a058c20d03a62c7481f830b034e2cfa050c0b1011e2b0400282cb04aa2c741b6837b167e18dc5b54071814219140338071013a4c6a038c0c10142010c0028071027230a4113915a80e30304050866111120014047822300e2076406a80dd01ae24ac08040d5800a026c246813680e30c8c03840c18a12028604d82230182037c06a85e11cf20594050824e81ab037c03380050136088c0708119037606b40f4824f0aba14c40b284a9093e275406a41198136038406f80c1259a019c002808f0446052c32181e509521cf413484d702ca054c6a4892d023200c4080813c8297026c07080df00ce001411185370a624a940b281e909ae1b2c38889d50cee0a0208cc2230a5212a4167851d0202464206fc0c10136088c0ae824f0a6e190c050c1bb04d1019e04d826b01c206ec03380a101be08d408c825b00d2190c0aa90828233026c1118645084e010c841808681bf019c04d80e1014209ac36581bb011e05740998069084e010c09181c303f2208408980df023205ac1324113865e2de206fc4d103ae088c420884321fa1ebc21b80de8143026c11180a304920574099847924cd019e04d8067014605b402b406782261344033826b0376026c07081610296058c05041618136088c0b292670c9e420c18b92328297134400780668257075c11c812900322322089c23509a2019c0b6816f001e0922080c19703124492046c2231f6e0232033c09b0556058c00a400580ce029400240a389a20a8a002c06702c6026c1118005131206b2002c00500ce058c04d8223008606ec9388268800b019c0b1809b01c2001411180a324ce077c29b86d10581028e04d80a32766193c32181068147019c0b1809b009e0284052935e814301a446e80a080cf026c002822300ce04040898015025204ac0eb84d10002067c05192008257026c957935f04de)))) (q (q (ReplayFast.packedGroup 6 0xc71c827f08c2082c0ba8303005e0a6c036800d042207b401a81b68007000c002800b009a468c017801704fe015400a931b0c3211dc00f8023005205f400c8f8d006600ec3b1885d00821b2c08c40418dbe26fc0ce810f02b500ee0b980410c8e0a0a019d425092d00a60ae82a101063a0c859819d09f5008e13f8619000a032c0578dfb242a01f4150873f00fe50fc2fd80d301f9007e0b7816505420066054805e80070014005804d005e005c13f8055002a4c6c23b80cb017a00640d886cb0002007c066800301c603f490a80f904ba12548128343033a13ec03a830900a601b42cd80cf109a0ad456440038016005432e80050196002c0268055002a4c6c08091a300321b2c00b8619003e008c379800108ee029c2698003033a15d444e9403160d000e00a820500060674242402385060e9412e820504a9007e002800b002a005c00c86cb000201348d180552636186406593eb01ae00a403c865d014e134c0ce81348033002c08c4017809a07fc00a401182ba0224098400b800a032c11280050196002c2b8917880171a5c002929728421b72002c223013600cc0088017035e08c40d8800b00ce4624002805526364aac0a285e101bd001600c80110066005c0d78223013608c40d880672312001412b4019813600cc00b81af000a00440478223001608c40d880670032462400f4019844608c402a93eb26364aac9698144802f023c008803300320b1c04d91a9004606ec04a83e90192005c0218261244e461410c4023802200cc00c82c72352026c02183e7133a01cc010c1ab04c1007e05f80068033007c0d3801904d6001c01080c900762b341458ad28043007c0d380330032001c01280430042008c47380d10186024c0758ab88047026c00f801901ba3dca010cad915a22b4c571828d155d007e0d881ab00cd006604d81d709a2004401991850086088c0c08019052a06840ae85e10a6649a4023917700de15c419d82528033088c26881d7030209ac8c286b30c4608e42e8801904a60cec19e83b9027a06a40a080b6802300cc04d8011001602e402240118016011404d80330dae075401980450dae023c0d7917f0ae21b4c0088043034e008415e8d5f0d9a048c975926b0dae4a6c0629313003e08dc1324021808a068c04d80330dae023c0d7917f00424bfc36980110446008c0be83090cc2222402c81bd0ee6016c8a8847b0dd20cec7ba40598da61b5c37a82b723ed0116008803301360384022800b034e01c438a91f705b1011604d800b00ad004604d80a30266075c26884ff0066010c1118011010e11e4373864308021cf2008c1d70136134427f80a30066010c1118011008a002c3af8401013a15d40ae899327590046051806902be0042022c09b014604cc0eb84d109fe1bc40198043044649c48bb809d00ae00840a98085035e011c91a8901143100ce154803302ca002c0f782d1000a011416a81bb05521b8c36f865f136101160d382a90066019c18481ef01c2023c02c831710da251c1c491f700ba180c022405d96d62c8c16d8ac680b30aa40f7803306120384002808f034e0c8c07389c110da070c3f1859f008a02b40944053955e2b4c0a78ae28067198c019404585122b02019c00b03de0aa40558056805b188c15489670a221b9c8aa85ef01c21cea013c0091ede0024122802d0e8e3dcc7b881bb004e0c744ce402d80123daa013c009055205d402b8f651df2009c23081c6804f05d477c851d07de3d4401980591e9203c4405925900a6018c0b28f4a80372db45a382df16f1004e01380130012023c0ce81a5063a00bc0dd806d002a015c022802f0376147447e802d02a20fbc00c801b198a17b42f584dd08be0604129833b067a15d2022c8fd0ae210bc34f9160805b03747b8802503e607346c780d0804f002400a805711fa09840cd864b0dc1004e004801500ae23f401c819b0582192c0ed86e08013026c0fa81ef02ee05640b3817902d200240138013265a098c0224013805a004a013c02700f501160f7814301361f24017830300da062a016d1a900c100260b4817902ee07bc04d800910b200b4a10932d132d00b60b48159005a07bc04890c103d63d12016c1ef03ea05e40ac8169008a46240b8402b835e0734121400982f202c400481af013607d493c884f03de491c38a816702d201148c4826d1146017409681dd02fe429c86181eb1e8d00260f781f5013602c40d7802d006e076c349822900560cdc19a93bf0012491c427816702f20c0404d802f03de07d40bf8117138204dc11f818523120ab2058c1af019209fc0f781f50376026c125817902ee06e40308045263618648c4801704ce37fc10a4093967a2afc01286c1165a024c5b280fb0c0229ac1578af08127009455f8b3d0d822cb41ca818d0452024c08b87eb13fe1eb487e8b070612036a054c4d30dce0a5204eccf31d3e08ac720407ba8420112030c07b025601840f58f3a80f742dc84881f11e5901860f1812a807f4a5c3704009813a00fc03081eb2156002403d409d801200fc84682eb00f705a40884061801200fc79482eb02d23d0a01fc1590356434a004c009007e01ec0b48061215501ee0d5803e80c30f1c1618f30807f002401f82b3217900fe0ac90d2801300fc030800902964312004c06100f600fc04e8009284245f400b931b04a2) (q (ReplayFast.packedGroup 5 0x46a108697252e1b72005c08d0016015a006c00102ea002408c8009000205d400a80030da2083c00b400ba30a005a000c1a70016000400294212566003a000c00b000a0024017800d002a004400c801f003a058c0048005005e007c00a809910f6013c150819d0dba00f40f1909b000209fc30f868326be067c26980a70caa01b200fc01502c600f415081e3213900760018009002200640cb827f001a005404c800b009e001401786c704120afc247816302da44040188459007a0a8414d811d251603540f1806d022a078400b4019801600240068015009e004413f8005053a4aac0088009001a005404c800304fe001439f814d02361a5c341800b08ea013c1f1819710f6000400c8203241e04cc14c80a9014e1924370801d059a058c2fd401d833a13e200cc0110012003413f80050032358c4278651042d00660088009001a005404c800304fe001439f814d02361a5c0fb816d015100460058009001a00540279185012a0fac3118d631eaa04240328a6a801b197400580090006001400f9189230a09fc2ed800d04661ecc0998019242d0036001865d0016007c8c491850bb6002412c827f040a0034002801d057e34c411886cb000e0a3c614913b01fa004401780cb0326134c00c8fdf23761bd40e1812f0b36044c06781911ad9007e0048003002e0024006801d8da2046200bc0bf01d10036006800b000a0024017800304221f34092827f02c605b400c8629047a3574003400d8012000c00b80c10422082c00640179eca3d740f58ef8801b002c0028009005e000c10a82170f9a049413f816302da006433f8f5c8017001400480030176041c026821101da002400181070016027c081801c8017041c04f801d004a1b44233907a800700240018049000a032c005800d020e05b40ba801701ba0fac12085e50c4607a44628ffb0071005e001800b001a041c8d180171c7211dc04c810707c609fc43d801f03b6043200fc17502da0014017801f02ea05b40b1827b020e00140848023109e00f43a58194804717b435d86f1092e041439182a5033a1b6432490da803f0a540f484d300723fec36e4017800a002c00681070006012445192ab1f7e17942f0827f0e7605d401c400d80060124005800d263601440018049001a4c6c0058005019615c41098201034e03748a180b3235a051c0b6801f002e0194859401780924c6c10982010cc2197410880230d8a005a011c04926360804072827314d5007e01780a1011a005e09c8a6a801b000c00280cb001a450c3e6816d054607a426980ee801b000c002827f002e00340b68018802f002c2438050801b000c0b180050016) (ReplayFast.packedGroup 4 0x23bc37a8aeb02661ffc1b985230381000e00280cb000207bc0ed8229000609643498859006e4fac06393bf22c2002600082a903de029493640038002076c0d382a903de08a40038247000a032c01280dd0006049c0c980c303de3dca001c00103b6069c15481ef0452001c12380050196000c5b3809315b1000e06e802508a63dcc0f980c3039a0e54560818301e9000600081590002000c36981af00124614216801680130014000800328421b4c36b81af004a002412f81d520f6434c10881fb00d64042004c001000a000ca1086d703aa00040d781a700061b34369800501960844105801701ba450c143822905963e0c57e8b0f159a1aa45804003800a00040d78003256606cc05c4003800200240d5800321390026004813f000a00040d7804f07d6188c14e8020801304fc04580050002032c0d784b10376032406280fd00120f1c027892f012a46141f586db0bc2178c311802b02ea24c412b80bd1f362abc05a904b0fca1fc442f804b0e9a4362004c001019203f4062813f000a032c13c8aaf034e068c0b68175253608a48b98099016a0da40048505054601dc37a856b0062264405e8dbc80132b6c37d810b0e2a49e44f088388007020483d4001800a0034a10803f001200040ba800500060034a1080570016004452987c90431))) (q (ReplayFast.packedGroup 3 0xa5c5608621140627ec00380d91639003e569843915b5002e00680010cc607bc15480a500ae001406581a707ba00940058ad3155e0e242578ee71596242c567400b801a00140658001072a002c2578a03000e242c55a400b834e1664006800b06d21df4000866303de0aa40528057001200140078309063a05fc117400d80120fc4000866303de0aa405280570006001406581a7168a00345bc859907124d140ab88eb16d61fb488183dd15c203fc07b890b164500360018001037607bc13f86630552029402b81b9050a14745b5800501962b1c004811f16460c8c10d400b86d20e547ea8a03283620dc2578b3f162a) (q (ReplayFast.packedGroup 2 0x9a003c007018623fc1458ab8801703240008663014a0aa40f781e7027500260068003004a002400080050196069c5a38ac915c61aa43008b2512162bea001c0030012000433181ef0552029402b83c7034e09fc04b801a8013003400483f1000a032c0d3800b001e1664391941b11d623b487c9103228e) (ReplayFast.packedGroup 1 0x8005005d000600082a903de069c00280cb014a198c02b8003004a00240dc81bb01920a1428e800b01ba001c00081ef0552015c0028013005a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38940 : (runProg 6 (evenMask 217) (s38940,get4 s38940 0) p38940).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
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
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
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
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5931 := (m.poolC false [51] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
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
  have Z6027 := (m.poolC false [3, 63] [60] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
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
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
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
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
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
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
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
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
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
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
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
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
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
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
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
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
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
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6711 := (m.poolC false [58, 63] [60] 0 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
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
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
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
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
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
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h24 h44 h46 h60 h64 h72 h76 h79 h80 h84 h103 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u124 := (R u60 Z3052 60)
  have good : Claims4 f s38940 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3467,Z7543,(R u1 Z3 1)⟩,⟨(R u84 Z1017 84),(R Z4392 u103 103),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1812 u103 103),(R Z5278 u79 79),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2524 49),Z6432,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z127 65),Z3719,(R Z7758 u64 64),(R u65 Z127 65)⟩,⟨(R Z1196 u88 88),Z4604,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1966,Z5623,Z1966,Z1966⟩,⟨(R u120 Z2762 120),(R Z6600 u64 64),(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R (R (R Z3984 u8 8) u72 72) u79 79),(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨Z1409,(R (R Z4815 u8 8) u72 72),Z1409,Z1409⟩,⟨Z2184,Z6016,Z2184,Z2184⟩,⟨Z2965,Z6798,Z2965,Z2965⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4156,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1553,(R Z5062 u79 79),Z1553,Z1553⟩,⟨(R u109 Z2361 109),Z6200,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3234 u64 64),Z7091,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3540,(R Z7605 u44 44),(R u65 Z24 65)⟩,⟨Z1042,(R Z4440 u103 103),Z1042,Z1042⟩,⟨(R Z1844 u44 44),(R Z5423 u103 103),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u113 Z2555 113),Z6512,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u76 Z182 76),Z3764,Z7789,(R u76 Z182 76)⟩,⟨(R u93 Z1293 93),Z4688,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1990,Z5712,Z1990,Z1990⟩,⟨Z2785,(R Z6632 u44 44),Z2785,Z2785⟩⟩,⟨⟨(R u76 Z486 76),(R (R Z4004 u8 8) u72 72),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u76 Z1451 76),(R (R Z4833 u8 8) u72 72),(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨Z2224,Z6062,Z2224,Z2224⟩,⟨(R u60 Z3004 60),Z6854,(R u60 Z3004 60),(R u60 Z3004 60)⟩⟩,⟨⟨(R Z745 u16 16),(R Z4199 u79 79),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1594 93),Z5113,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u45 Z2398 45),Z6254,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3300,(R Z7171 u64 64),Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3614,Z7709,(R u1 Z42 1)⟩,⟨(R u24 Z1109 24),Z4488,(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨Z1861,Z5462,Z1861,Z1861⟩,⟨(R u113 Z2602 113),(R Z6542 u44 44),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z265,Z3823,(R Z7816 u64 64),Z265⟩,⟨Z1350,(R (R Z4761 u8 8) u72 72),Z1350,Z1350⟩,⟨(R u120 Z2068 120),Z5875,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨Z2831,Z6662,Z2831,Z2831⟩⟩,⟨⟨Z525,(R (R Z4022 u8 8) u72 72),Z525,Z525⟩,⟨(R u93 Z1490 93),(R (R Z4853 u8 8) u72 72),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u76 Z2272 76),(R Z6098 u64 64),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R Z3049 u124 124),Z6876,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4248 u79 79),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5208 u79 79),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u80 Z2477 80),Z6362,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3337,(R Z7313 u44 44),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3661,Z7739,(R u1 Z89 1)⟩,⟨(R u24 Z1149 24),Z4549,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z1924,Z5531,Z1924,Z1924⟩,⟨(R u120 (R u84 Z2667 84) 120),Z6570,(R u120 (R u84 Z2667 84) 120),(R u120 (R u84 Z2667 84) 120)⟩⟩,⟨⟨(R Z299 u72 72),Z3877,(R Z7842 u64 64),(R Z299 u72 72)⟩,⟨Z1376,(R (R (R Z4782 u8 8) u72 72) u79 79),Z1376,Z1376⟩,⟨Z2145,Z5980,Z2145,Z2145⟩,⟨(R u120 (R Z2891 u88 88) 120),Z6692,(R u120 (R Z2891 u88 88) 120),(R u120 (R Z2891 u88 88) 120)⟩⟩,⟨⟨(R u76 Z594 76),(R (R Z4046 u8 8) u72 72),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u29 Z1506 29),(R (R (R Z4877 u8 8) u72 72) u103 103),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2317 109),Z6148,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7007,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z934,(R Z4340 u103 103),Z934,Z934⟩,⟨Z1753,(R Z5233 u79 79),Z1753,Z1753⟩,⟨(R u113 Z2506 113),Z6394,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3413,(R Z7515 u44 44),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3493,(R Z7547 u44 44),(R u1 Z8 1)⟩,⟨(R u84 Z1024 84),Z4414,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R Z1817 u103 103),(R (R Z5285 u79 79) u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2528 49),Z6442,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z139,Z3735,(R Z7769 u44 44),Z139⟩,⟨Z1200,(R Z4626 u103 103),Z1200,Z1200⟩,⟨Z1971,Z5652,Z1971,Z1971⟩,⟨Z2769,Z6608,Z2769,Z2769⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z3992 u8 8) u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1413,(R (R Z4819 u8 8) u72 72),Z1413,Z1413⟩,⟨Z2188,Z6024,Z2188,Z2188⟩,⟨Z2989,(R Z6838 u64 64),Z2989,Z2989⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4166,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1557 29),(R Z5072 u79 79),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2365 109),Z6210,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3245,(R Z7138 u44 44),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3550,(R Z7613 u44 44),(R u65 Z28 65)⟩,⟨(R u93 Z1076 93),Z4446,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1848,Z5434,Z1848,Z1848⟩,⟨Z2574,Z6520,Z2574,Z2574⟩⟩,⟨⟨(R u1 Z195 1),Z3774,(R Z7797 u44 44),(R u1 Z195 1)⟩,⟨Z1309,Z4707,Z1309,Z1309⟩,⟨Z1996,Z5723,Z1996,Z1996⟩,⟨Z2805,(R Z6640 u44 44),Z2805,Z2805⟩⟩,⟨⟨(R u76 Z496 76),(R (R Z4008 u8 8) u72 72),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u29 Z1471 29),(R (R Z4839 u8 8) u72 72),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2231,Z6070,Z2231,Z2231⟩,⟨Z3016,Z6858,Z3016,Z3016⟩⟩,⟨⟨(R u80 (R u76 Z815 76) 80),(R Z4206 u79 79),(R u80 (R u76 Z815 76) 80),(R u80 (R u76 Z815 76) 80)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5131,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R (R Z2433 u79 79) u103 103),Z6262,(R (R Z2433 u79 79) u103 103),(R (R Z2433 u79 79) u103 103)⟩,⟨(R Z3313 u124 124),Z7245,(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3619,(R Z7716 u44 44),(R u65 Z62 65)⟩,⟨Z1127,Z4506,Z1127,Z1127⟩,⟨Z1866,Z5471,Z1866,Z1866⟩,⟨(R u113 Z2612 113),Z6550,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z281,Z3854,(R Z7820 u44 44),Z281⟩,⟨Z1354,(R (R Z4767 u8 8) u72 72),Z1354,Z1354⟩,⟨Z2083,Z5935,Z2083,Z2083⟩,⟨(R u120 Z2869 120),(R Z6670 u64 64),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R Z534 u12 12),(R (R Z4026 u8 8) u72 72),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u93 Z1494 93),(R (R Z4859 u8 8) u72 72),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2279,Z6114,Z2279,Z2279⟩,⟨(R u60 Z3056 60),(R Z6910 u44 44),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z901,Z4316,Z901,Z901⟩,⟨Z1723,(R Z5213 u79 79),Z1723,Z1723⟩,⟨(R u80 Z2481 80),Z6369,(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3353,Z7350,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3677,Z7743,(R u1 Z99 1)⟩,⟨(R u24 Z1155 24),Z4556,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1940,(R Z5543 u103 103),Z1940,Z1940⟩,⟨(R u49 Z2693 49),Z6578,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z317,Z3881,(R Z7852 u64 64),Z317⟩,⟨Z1383,(R (R Z4801 u8 8) u72 72),Z1383,Z1383⟩,⟨(R (R Z2159 u44 44) u46 46),Z5992,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨(R u113 Z2927 113),(R Z6700 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u76 Z600 76),(R Z4123 u79 79),(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R u29 Z1510 29),(R (R Z4884 u8 8) u72 72),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2321 109),Z6158,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3180 u64 64),(R Z7015 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z959 u20 20),Z4351,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1760,(R Z5247 u79 79),Z1760,Z1760⟩,⟨(R u113 Z2510 113),Z6408,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3427,(R Z7524 u44 44),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3500,(R (R Z7551 u44 44) u64 64),(R u1 Z14 1)⟩,⟨(R u84 Z1031 84),Z4423,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1822,(R Z5296 u79 79),Z1822,Z1822⟩,⟨(R u49 Z2532 49),Z6494,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R (R Z164 u8 8) u20 20),Z3741,(R Z7775 u64 64),(R (R Z164 u8 8) u20 20)⟩,⟨(R (R u24 (R (R Z1227 u8 8) u20 20) 24) u56 56),(R Z4644 u103 103),(R (R u24 (R (R Z1227 u8 8) u20 20) 24) u56 56),(R (R u24 (R (R Z1227 u8 8) u20 20) 24) u56 56)⟩,⟨Z1975,Z5656,Z1975,Z1975⟩,⟨(R u120 Z2773 120),Z6616,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z459,(R (R Z3996 u8 8) u72 72),Z459,Z459⟩,⟨(R u60 Z1426 60),(R (R Z4825 u8 8) u72 72),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2207,Z6030,Z2207,Z2207⟩,⟨(R Z2993 u124 124),Z6842,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R (R Z693 u16 16) u46 46),Z4183,(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨(R u29 Z1567 29),(R Z5094 u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2384 45),Z6220,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3260,(R Z7151 u64 64),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3564,Z7625,(R u65 Z34 65)⟩,⟨(R u93 Z1088 93),Z4464,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1853,Z5445,Z1853,Z1853⟩,⟨(R u49 Z2578 49),Z6528,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3799,(R Z7801 u44 44),(R u65 Z226 65)⟩,⟨Z1323,(R (R Z4753 u8 8) u72 72),Z1323,Z1323⟩,⟨Z2030,(R Z5731 u103 103),Z2030,Z2030⟩,⟨(R Z2811 u56 56),(R Z6648 u44 44),(R Z2811 u56 56),(R Z2811 u56 56)⟩⟩,⟨⟨(R u76 Z500 76),(R (R Z4012 u8 8) u72 72),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u29 Z1476 29),(R (R Z4843 u8 8) u72 72),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2236,Z6078,Z2236,Z2236⟩,⟨Z3041,(R Z6864 u44 44),Z3041,Z3041⟩⟩,⟨⟨(R u80 (R (R Z827 u72 72) u79 79) 80),(R Z4220 u79 79),(R u80 (R (R Z827 u72 72) u79 79) 80),(R u80 (R (R Z827 u72 72) u79 79) 80)⟩,⟨(R u80 Z1648 80),(R Z5140 u103 103),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),Z6274,(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3320,(R Z7271 u64 64),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3635,Z7725,(R u65 Z66 65)⟩,⟨Z1140,Z4511,Z1140,Z1140⟩,⟨Z1870,Z5476,Z1870,Z1870⟩,⟨(R u113 Z2616 113),Z6558,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z291,Z3861,(R Z7825 u44 44),Z291⟩,⟨Z1358,(R (R (R Z4772 u8 8) u72 72) u79 79),Z1358,Z1358⟩,⟨(R u109 Z2110 109),Z5958,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u120 Z2877 120),Z6678,(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨(R u76 Z546 76),(R (R Z4030 u8 8) u72 72),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u93 Z1498 93),(R (R Z4867 u8 8) u72 72),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R Z2289 u124 124),Z6130,(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),(R Z6952 u44 44),(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩,⟨⟨(R Z907 u20 20),Z4324,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1732,(R Z5220 u79 79),Z1732,Z1732⟩,⟨(R u49 Z2492 49),Z6378,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3372,(R Z7377 u44 44),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3689,(R Z7747 u64 64),(R u1 Z103 1)⟩,⟨Z1174,Z4564,Z1174,Z1174⟩,⟨Z1951,Z5593,Z1951,Z1951⟩,⟨(R u113 Z2719 113),Z6586,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z323 u8 8),Z3886,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1396,(R (R (R Z4805 u8 8) u72 72) u103 103),Z1396,Z1396⟩,⟨Z2173,Z6000,Z2173,Z2173⟩,⟨(R u113 Z2939 113),(R Z6708 u64 64),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u80 (R u76 Z604 76) 80),Z4134,(R u80 (R u76 Z604 76) 80),(R u80 (R u76 Z604 76) 80)⟩,⟨(R u93 Z1530 93),(R (R Z4892 u8 8) u72 72),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2325 109),Z6170,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3196,(R Z7020 u44 44),Z3196,Z3196⟩⟩,⟨⟨(R u84 Z968 84),Z4365,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1765,(R Z5253 u79 79),Z1765,Z1765⟩,⟨(R u113 Z2514 113),Z6416,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3455,Z7535,Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3506,Z7588,(R u65 Z20 65)⟩,⟨(R (R u84 Z1038 84) u88 88),Z4429,(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨Z1830,Z5418,Z1830,Z1830⟩,⟨(R u113 Z2551 113),Z6502,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u84 (R u76 Z175 76) 84),Z3760,(R Z7779 u44 44),(R u84 (R u76 Z175 76) 84)⟩,⟨(R u93 Z1281 93),Z4668,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1984,Z5662,Z1984,Z1984⟩,⟨Z2777,Z6624,Z2777,Z2777⟩⟩,⟨⟨Z477,(R (R Z4000 u8 8) u72 72),Z477,Z477⟩,⟨(R u84 Z1444 84),(R (R Z4829 u8 8) u72 72),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R Z2212 u44 44),Z6048,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2997,(R Z6847 u64 64),Z2997,Z2997⟩⟩,⟨⟨(R u80 Z712 80),(R Z4194 u79 79),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u93 Z1581 93),Z5106,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2394 45),Z6238,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3293,(R Z7156 u44 44),Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3591,(R Z7696 u64 64),(R u1 Z38 1)⟩,⟨(R u24 Z1099 24),Z4476,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1857,Z5455,Z1857,Z1857⟩,⟨(R u49 Z2588 49),Z6534,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3816,Z7808,(R u65 Z239 65)⟩,⟨Z1341,(R (R Z4757 u8 8) u72 72),Z1341,Z1341⟩,⟨Z2041,Z5772,Z2041,Z2041⟩,⟨(R u120 Z2818 120),Z6654,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z504,(R (R (R Z4018 u8 8) u72 72) u103 103),Z504,Z504⟩,⟨(R u93 Z1486 93),(R (R Z4849 u8 8) u72 72),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2240,Z6088,Z2240,Z2240⟩,⟨Z3045,Z6872,Z3045,Z3045⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4228 u79 79),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5147,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u80 Z2470 80),Z6288,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3328,(R Z7291 u64 64),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3645,(R Z7734 u44 44),(R u65 Z70 65)⟩,⟨(R Z1145 u88 88),Z4527,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u109 Z1905 109),Z5521,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R (R Z2651 u20 20) u56 56),(R Z6565 u64 64),(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨(R Z295 u72 72),Z3873,(R (R Z7831 u44 44) u64 64),(R Z295 u72 72)⟩,⟨Z1366,(R (R (R (R Z4776 u8 8) u72 72) u79 79) u103 103),Z1366,Z1366⟩,⟨(R u109 Z2122 109),Z5968,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u120 Z2887 120),Z6683,(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨Z558,(R (R Z4042 u8 8) u72 72),Z558,Z558⟩,⟨(R u29 Z1502 29),(R (R Z4871 u8 8) u72 72),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2313 109),Z6138,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6992,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u84 Z923 84),Z4333,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1736,(R (R Z5227 u79 79) u103 103),Z1736,Z1736⟩,⟨(R u49 Z2498 49),Z6386,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3384,Z7493,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3710,(R Z7751 u44 44),(R u65 Z117 65)⟩,⟨Z1192,(R Z4592 u103 103),Z1192,Z1192⟩,⟨Z1960,Z5608,Z1960,Z1960⟩,⟨Z2734,Z6594,Z2734,Z2734⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),(R (R Z3979 u8 8) u72 72),(R (R (R Z348 u72 72) u79 79) u103 103),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨Z1404,(R (R Z4811 u8 8) u72 72),Z1404,Z1404⟩,⟨Z2179,Z6008,Z2179,Z2179⟩,⟨(R u60 Z2950 60),(R Z6724 u44 44),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R u80 (R u76 Z610 76) 80),Z4142,(R u80 (R u76 Z610 76) 80),(R u80 (R u76 Z610 76) 80)⟩,⟨(R u93 Z1534 93),(R (R Z4903 u8 8) u72 72),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2357 109),Z6184,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3208,(R Z7061 u44 44),Z3208,Z3208⟩⟩,⟨⟨(R u84 Z972 84),Z4384,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1789,(R Z5261 u79 79),Z1789,Z1789⟩,⟨(R u113 Z2519 113),(R Z6424 u44 44),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3462,(R Z7539 u44 44),Z3462,Z3462⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3488,Z7544,(R u1 Z4 1)⟩,⟨(R u84 Z1018 84),Z4400,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R Z1813 u103 103),(R Z5279 u79 79),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2525 49),Z6434,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z128 65),Z3722,Z7761,(R u65 Z128 65)⟩,⟨(R Z1197 u88 88),Z4616,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1967,(R Z5625 u103 103),Z1967,Z1967⟩,⟨(R u120 Z2763 120),(R Z6602 u44 44),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z3989 u8 8) u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1410,(R (R Z4816 u8 8) u72 72),Z1410,Z1410⟩,⟨Z2185,Z6018,Z2185,Z2185⟩,⟨Z2978,Z6801,Z2978,Z2978⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4159 u103 103),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1554 29),(R (R Z5065 u79 79) u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2362 109),Z6202,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R Z3235 u64 64),(R Z7100 u44 44),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3545,Z7607,(R u65 Z25 65)⟩,⟨(R u29 Z1044 29),Z4442,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1845,Z5425,Z1845,Z1845⟩,⟨(R u113 Z2556 113),Z6514,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u84 Z183 84),Z3765,(R Z7790 u64 64),(R u84 Z183 84)⟩,⟨(R u93 Z1299 93),Z4690,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1993,(R Z5717 u103 103),Z1993,Z1993⟩,⟨Z2787,(R Z6634 u44 44),Z2787,Z2787⟩⟩,⟨⟨(R u76 Z488 76),(R (R Z4005 u8 8) u72 72),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u84 (R u76 Z1453 76) 84),(R (R Z4836 u8 8) u72 72),(R u84 (R u76 Z1453 76) 84),(R u84 (R u76 Z1453 76) 84)⟩,⟨Z2225,Z6064,Z2225,Z2225⟩,⟨(R u60 Z3005 60),(R Z6855 u64 64),(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4200 u79 79),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1606,Z5114,Z1606,Z1606⟩,⟨(R u109 Z2409 109),Z6256,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u120 Z3304 120),Z7206,(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3615,(R Z7711 u64 64),(R u1 Z43 1)⟩,⟨(R u24 Z1111 24),Z4490,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1862,Z5463,Z1862,Z1862⟩,⟨(R u113 Z2603 113),(R Z6544 u44 44),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z267,Z3824,(R Z7817 u64 64),Z267⟩,⟨Z1351,(R (R Z4762 u8 8) u72 72),Z1351,Z1351⟩,⟨(R u120 Z2070 120),Z5879,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R Z2839 u103 103),Z6664,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z528,(R (R Z4023 u8 8) u72 72),Z528,Z528⟩,⟨(R u93 Z1491 93),(R (R Z4854 u8 8) u72 72),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2273,Z6102,Z2273,Z2273⟩,⟨(R Z3050 u124 124),(R Z6877 u64 64),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4250 u79 79),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5209 u79 79),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2478,Z6364,Z2478,Z2478⟩,⟨Z3339,Z7318,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3668,(R Z7740 u64 64),(R u1 Z90 1)⟩,⟨(R u24 Z1151 24),Z4551,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z1931,Z5536,Z1931,Z1931⟩,⟨(R u120 (R u84 Z2673 84) 120),Z6572,(R u120 (R u84 Z2673 84) 120),(R u120 (R u84 Z2673 84) 120)⟩⟩,⟨⟨Z300,Z3878,Z7844,Z300⟩,⟨Z1380,(R (R (R Z4783 u8 8) u72 72) u79 79),Z1380,Z1380⟩,⟨Z2156,Z5986,Z2156,Z2156⟩,⟨(R u120 (R Z2892 u88 88) 120),Z6694,(R u120 (R Z2892 u88 88) 120),(R u120 (R Z2892 u88 88) 120)⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R (R Z4047 u8 8) u72 72),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u29 Z1507 29),(R (R (R Z4878 u8 8) u72 72) u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2318 109),Z6150,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7008 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z936,Z4344,Z936,Z936⟩,⟨Z1755,(R Z5234 u79 79),Z1755,Z1755⟩,⟨(R u113 Z2507 113),Z6396,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3417,Z7519,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3495,(R Z7548 u44 44),(R u1 Z11 1)⟩,⟨(R u84 Z1025 84),Z4416,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1818,(R (R Z5286 u79 79) u103 103),Z1818,Z1818⟩,⟨(R u49 Z2529 49),Z6444,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z141,Z3737,Z7770,Z141⟩,⟨(R u24 Z1203 24),(R Z4627 u103 103),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z1972,Z5653,Z1972,Z1972⟩,⟨Z2770,Z6610,Z2770,Z2770⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z3993 u8 8) u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1414,(R (R Z4820 u8 8) u72 72),Z1414,Z1414⟩,⟨Z2189,(R Z6026 u64 64),Z2189,Z2189⟩,⟨Z2990,Z6839,Z2990,Z2990⟩⟩,⟨⟨Z671,Z4167,Z671,Z671⟩,⟨(R u29 Z1564 29),Z5088,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2381,Z6212,Z2381,Z2381⟩,⟨Z3256,(R Z7144 u64 64),Z3256,Z3256⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3553,(R Z7614 u44 44),(R u65 Z29 65)⟩,⟨(R u93 Z1077 93),Z4447,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1849,Z5441,Z1849,Z1849⟩,⟨Z2575,Z6522,Z2575,Z2575⟩⟩,⟨⟨(R u1 Z206 1),Z3778,(R Z7798 u44 44),(R u1 Z206 1)⟩,⟨Z1311,Z4730,Z1311,Z1311⟩,⟨Z1998,Z5724,Z1998,Z1998⟩,⟨Z2807,(R Z6642 u44 44),Z2807,Z2807⟩⟩,⟨⟨(R u76 Z497 76),(R (R Z4009 u8 8) u72 72),(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R u29 Z1472 29),(R (R Z4840 u8 8) u72 72),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2232,Z6072,Z2232,Z2232⟩,⟨Z3018,Z6861,Z3018,Z3018⟩⟩,⟨⟨(R u80 (R u76 Z816 76) 80),(R Z4208 u79 79),(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨(R u80 Z1638 80),Z5136,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2435,(R Z6268 u44 44),Z2435,Z2435⟩,⟨Z3317,(R Z7250 u44 44),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3620,(R (R Z7717 u44 44) u64 64),(R u65 Z63 65)⟩,⟨Z1128,Z4508,Z1128,Z1128⟩,⟨Z1867,Z5472,Z1867,Z1867⟩,⟨(R u113 Z2613 113),Z6552,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z282,Z3858,(R Z7821 u44 44),Z282⟩,⟨Z1355,(R (R (R Z4769 u8 8) u72 72) u79 79),Z1355,Z1355⟩,⟨(R u45 Z2084 45),Z5939,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u120 Z2871 120),(R Z6672 u64 64),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨(R Z536 u12 12),(R (R Z4027 u8 8) u72 72),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1495 93),(R (R (R Z4860 u8 8) u72 72) u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u76 Z2281 76),Z6116,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R u60 Z3061 60),(R Z6925 u44 44),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z902,Z4318,Z902,Z902⟩,⟨Z1725,(R (R Z5214 u79 79) u103 103),Z1725,Z1725⟩,⟨Z2482,Z6371,Z2482,Z2482⟩,⟨Z3355,(R Z7363 u44 44),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3682,Z7744,(R u1 Z100 1)⟩,⟨(R u24 Z1157 24),(R Z4557 u103 103),(R u24 Z1157 24),(R u24 Z1157 24)⟩,⟨Z1943,(R Z5551 u103 103),Z1943,Z1943⟩,⟨(R u113 Z2708 113),Z6580,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z318,Z3882,Z318,Z318⟩,⟨Z1388,(R (R Z4802 u8 8) u72 72),Z1388,Z1388⟩,⟨(R (R Z2162 u44 44) u46 46),Z5994,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨(R u113 Z2928 113),Z6702,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u76 Z601 76),(R Z4124 u79 79),(R u76 Z601 76),(R u76 Z601 76)⟩,⟨(R u93 Z1527 93),(R (R Z4887 u8 8) u72 72),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2322 109),Z6162,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z7016 u44 44),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R Z960 u20 20),Z4361,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1761,(R Z5249 u79 79),Z1761,Z1761⟩,⟨(R u113 Z2511 113),Z6410,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3451,Z7531,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3501,Z7559,(R u1 Z16 1)⟩,⟨(R u84 Z1035 84),Z4424,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1824,(R Z5301 u79 79),Z1824,Z1824⟩,⟨Z2548,Z6496,Z2548,Z2548⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),Z3756,(R Z7776 u44 44),(R (R Z165 u12 12) u20 20)⟩,⟨Z1254,Z4651,Z1254,Z1254⟩,⟨Z1976,Z5657,Z1976,Z1976⟩,⟨(R u120 Z2774 120),Z6618,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z466,(R (R Z3997 u8 8) u72 72),Z466,Z466⟩,⟨Z1440,(R (R Z4826 u8 8) u72 72),Z1440,Z1440⟩,⟨Z2209,Z6034,Z2209,Z2209⟩,⟨(R Z2994 u124 124),Z6843,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R (R Z694 u16 16) u46 46),Z4184,(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨(R u29 Z1568 29),Z5096,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2385 45),Z6222,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3261,(R Z7152 u44 44),Z3261,Z3261⟩⟩⟩,⟨⟨⟨Z35,Z3566,(R Z7629 u64 64),Z35⟩,⟨Z1095,Z4466,Z1095,Z1095⟩,⟨Z1854,Z5447,Z1854,Z1854⟩,⟨(R u49 Z2579 49),(R Z6530 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3800,(R (R Z7802 u44 44) u64 64),(R u65 Z227 65)⟩,⟨Z1327,(R (R Z4754 u8 8) u72 72),Z1327,Z1327⟩,⟨Z2031,Z5737,Z2031,Z2031⟩,⟨(R Z2812 u56 56),(R (R Z6650 u44 44) u64 64),(R Z2812 u56 56),(R Z2812 u56 56)⟩⟩,⟨⟨(R u76 Z501 76),(R (R Z4013 u8 8) u72 72),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u29 Z1483 29),(R (R Z4844 u8 8) u72 72),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2237,Z6080,Z2237,Z2237⟩,⟨Z3042,(R Z6866 u44 44),Z3042,Z3042⟩⟩,⟨⟨Z830,(R (R Z4223 u79 79) u103 103),Z830,Z830⟩,⟨(R u80 Z1651 80),Z5141,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),Z6278,(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,⟨Z3321,(R Z7273 u44 44),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3639,(R Z7731 u64 64),(R u65 Z67 65)⟩,⟨(R Z1142 u88 88),Z4512,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u45 Z1873 45),(R Z5486 u103 103),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2617 113),Z6560,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z292,Z3864,(R (R Z7826 u44 44) u64 64),Z292⟩,⟨Z1359,(R (R (R Z4773 u8 8) u72 72) u79 79),Z1359,Z1359⟩,⟨(R u109 Z2115 109),Z5960,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u120 Z2878 120),Z6680,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R u76 Z547 76),(R (R Z4031 u8 8) u72 72),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u93 Z1499 93),(R (R (R Z4868 u8 8) u72 72) u103 103),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2302 45),Z6132,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),(R Z6958 u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩,⟨⟨(R u84 Z920 84),Z4330,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1733,(R Z5221 u79 79),Z1733,Z1733⟩,⟨(R u49 Z2493 49),Z6380,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3373,(R Z7378 u44 44),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3690,(R Z7748 u44 44),(R u1 Z104 1)⟩,⟨Z1186,Z4566,Z1186,Z1186⟩,⟨Z1954,Z5596,Z1954,Z1954⟩,⟨(R u113 Z2720 113),Z6588,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z324 u8 8),Z3923,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1400,(R (R Z4806 u8 8) u72 72),Z1400,Z1400⟩,⟨Z2176,(R Z6002 u44 44),Z2176,Z2176⟩,⟨Z2942,(R Z6711 u64 64),Z2942,Z2942⟩⟩,⟨⟨(R u76 Z607 76),Z4135,(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R u93 Z1531 93),(R (R Z4893 u8 8) u72 72),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2326 109),Z6178,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3205,(R (R Z7021 u44 44) u64 64),Z3205,Z3205⟩⟩,⟨⟨(R u84 Z969 84),Z4368,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1770,(R Z5256 u79 79),Z1770,Z1770⟩,⟨(R u113 Z2515 113),Z6418,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3456,Z7536,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3519,Z7589,(R u65 Z21 65)⟩,⟨(R u84 Z1039 84),Z4432,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1831,Z5419,Z1831,Z1831⟩,⟨(R u113 Z2552 113),Z6504,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u76 Z176 76),Z3761,(R Z7780 u44 44),(R u76 Z176 76)⟩,⟨(R u93 Z1286 93),Z4671,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1985,Z5666,Z1985,Z1985⟩,⟨Z2778,(R Z6626 u64 64),Z2778,Z2778⟩⟩,⟨⟨Z478,(R (R Z4001 u8 8) u72 72),Z478,Z478⟩,⟨(R u76 Z1445 76),(R (R (R Z4830 u8 8) u72 72) u103 103),(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨Z2217,Z6050,Z2217,Z2217⟩,⟨(R Z2998 u124 124),Z6848,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z715,(R Z4196 u79 79),Z715,Z715⟩,⟨(R u93 Z1583 93),(R Z5107 u103 103),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 Z2395 45),Z6240,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3294,(R (R Z7157 u44 44) u64 64),Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3595,(R Z7698 u44 44),(R u1 Z39 1)⟩,⟨Z1105,Z4480,Z1105,Z1105⟩,⟨Z1858,(R Z5456 u103 103),Z1858,Z1858⟩,⟨(R u49 Z2589 49),Z6536,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z244,Z3818,Z7810,Z244⟩,⟨Z1347,(R (R Z4758 u8 8) u72 72),Z1347,Z1347⟩,⟨(R (R Z2053 u8 8) u56 56),Z5805,(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨(R u120 Z2820 120),Z6656,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z510,(R (R (R Z4019 u8 8) u72 72) u103 103),Z510,Z510⟩,⟨(R u93 Z1487 93),(R (R Z4850 u8 8) u72 72),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2241,Z6090,Z2241,Z2241⟩,⟨(R Z3046 u124 124),(R Z6873 u64 64),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4232 u79 79),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5148,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u80 Z2471 80),(R Z6292 u64 64),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3331,Z7309,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3649,Z7735,(R u65 Z71 65)⟩,⟨Z1146,Z4531,Z1146,Z1146⟩,⟨(R u109 Z1906 109),Z5522,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u120 Z2660 120),(R Z6566 u64 64),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R Z296 u72 72),Z3874,(R (R Z7832 u44 44) u64 64),(R Z296 u72 72)⟩,⟨Z1368,(R (R (R Z4777 u8 8) u72 72) u79 79),Z1368,Z1368⟩,⟨(R u109 Z2128 109),Z5974,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u120 (R Z2888 u88 88) 120),Z6684,(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨(R Z564 u79 79),(R (R Z4043 u8 8) u72 72),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u29 Z1503 29),(R (R Z4874 u8 8) u72 72),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2314 109),Z6140,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z6994 u44 44),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R u84 Z924 84),Z4334,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1737,(R Z5228 u79 79),Z1737,Z1737⟩,⟨(R u49 Z2500 49),Z6388,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3385,(R Z7494 u44 44),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3715,(R (R Z7753 u44 44) u64 64),(R u65 Z118 65)⟩,⟨Z1193,Z4596,Z1193,Z1193⟩,⟨Z1961,Z5612,Z1961,Z1961⟩,⟨Z2742,Z6596,Z2742,Z2742⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z3980 u8 8) u72 72),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1406,(R (R Z4812 u8 8) u72 72),Z1406,Z1406⟩,⟨Z2180,Z6010,Z2180,Z2180⟩,⟨(R u60 Z2958 60),Z6726,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u76 Z611 76),Z4146,(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R u93 Z1535 93),(R Z5058 u79 79),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2358 109),Z6194,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3209,Z7082,Z3209,Z3209⟩⟩,⟨⟨Z979,Z4386,Z979,Z979⟩,⟨Z1791,(R Z5262 u79 79),Z1791,Z1791⟩,⟨(R u113 Z2521 113),Z6426,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3463,Z7540,Z3463,Z3463⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3489,(R Z7545 u64 64),(R u1 Z5 1)⟩,⟨(R u84 Z1019 84),Z4401,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R Z1814 u103 103),(R Z5283 u79 79),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2526 49),Z6438,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z129 65),Z3724,(R Z7762 u64 64),(R u65 Z129 65)⟩,⟨(R Z1198 u88 88),Z4620,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1968,Z5633,Z1968,Z1968⟩,⟨(R u120 Z2764 120),(R Z6604 u44 44),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z3990 u8 8) u72 72),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1411,(R (R Z4817 u8 8) u72 72),Z1411,Z1411⟩,⟨Z2186,Z6020,Z2186,Z2186⟩,⟨Z2979,Z6813,Z2979,Z2979⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4160 u103 103),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1555 29),(R Z5066 u79 79),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2363 109),(R Z6206 u44 44),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3237,(R Z7106 u64 64),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3546,(R Z7611 u64 64),(R u65 Z26 65)⟩,⟨Z1065,Z4443,Z1065,Z1065⟩,⟨Z1846,Z5432,Z1846,Z1846⟩,⟨(R u113 Z2557 113),Z6516,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u84 (R u76 Z187 76) 84),Z3767,(R Z7795 u64 64),(R u84 (R u76 Z187 76) 84)⟩,⟨Z1304,Z4691,Z1304,Z1304⟩,⟨Z1994,Z5718,Z1994,Z1994⟩,⟨Z2801,(R Z6636 u44 44),Z2801,Z2801⟩⟩,⟨⟨(R u76 Z489 76),(R (R Z4006 u8 8) u72 72),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u84 (R u76 Z1456 76) 84),(R (R Z4837 u8 8) u72 72),(R u84 (R u76 Z1456 76) 84),(R u84 (R u76 Z1456 76) 84)⟩,⟨Z2229,Z6066,Z2229,Z2229⟩,⟨(R u60 Z3006 60),(R Z6856 u44 44),(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4202 u79 79),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u24 Z1611 24),Z5127,(R u24 Z1611 24),(R u24 Z1611 24)⟩,⟨(R u109 Z2411 109),Z6258,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R u120 Z3305 120),Z7207,(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3616,(R Z7712 u44 44),(R u1 Z44 1)⟩,⟨Z1114,Z4491,Z1114,Z1114⟩,⟨Z1864,Z5464,Z1864,Z1864⟩,⟨(R u113 Z2604 113),Z6546,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z269 u8 8),Z3825,(R Z7818 u44 44),(R Z269 u8 8)⟩,⟨Z1352,(R (R Z4763 u8 8) u72 72),Z1352,Z1352⟩,⟨(R u120 Z2073 120),Z5899,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u120 Z2867 120),Z6666,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z531,(R (R Z4024 u8 8) u72 72),Z531,Z531⟩,⟨(R u93 Z1492 93),(R (R Z4857 u8 8) u72 72),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u76 Z2275 76),Z6106,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3051,(R Z6882 u64 64),Z3051,Z3051⟩⟩,⟨⟨Z883,(R Z4252 u79 79),Z883,Z883⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5210 u79 79),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u80 Z2479 80),Z6366,(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨Z3351,(R Z7325 u44 44),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3672,(R Z7741 u44 44),(R u1 Z91 1)⟩,⟨(R u24 Z1152 24),Z4553,(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z1936,Z5541,Z1936,Z1936⟩,⟨(R u49 Z2682 49),(R Z6574 u44 44),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z314,Z3879,Z7846,Z314⟩,⟨Z1381,(R (R Z4799 u8 8) u72 72),Z1381,Z1381⟩,⟨(R (R Z2157 u44 44) u46 46),Z5988,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨Z2893,Z6696,Z2893,Z2893⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),(R (R Z4048 u8 8) u72 72),(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨(R u29 Z1508 29),(R (R (R Z4881 u8 8) u72 72) u103 103),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2319 109),Z6154,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7009 u44 44),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z957 u20 20),Z4347,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1756,(R Z5238 u79 79),Z1756,Z1756⟩,⟨(R u113 Z2508 113),(R Z6398 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3422,Z7520,Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3496,(R Z7549 u44 44),(R u1 Z12 1)⟩,⟨(R u84 Z1029 84),Z4418,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1819,(R (R Z5290 u79 79) u103 103),Z1819,Z1819⟩,⟨(R u49 Z2530 49),(R Z6446 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),Z3738,Z7771,(R (R (R Z162 u8 8) u12 12) u20 20)⟩,⟨(R (R u24 (R (R Z1224 u8 8) u20 20) 24) u56 56),(R Z4628 u103 103),(R (R u24 (R (R Z1224 u8 8) u20 20) 24) u56 56),(R (R u24 (R (R Z1224 u8 8) u20 20) 24) u56 56)⟩,⟨Z1973,Z5654,Z1973,Z1973⟩,⟨(R u120 Z2771 120),Z6612,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z3994 u8 8) u72 72),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u60 Z1417 60),(R (R Z4821 u8 8) u72 72),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2204,(R Z6027 u64 64),Z2204,Z2204⟩,⟨Z2991,Z6840,Z2991,Z2991⟩⟩,⟨⟨Z688,Z4171,Z688,Z688⟩,⟨(R u29 Z1565 29),Z5090,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2382,Z6214,Z2382,Z2382⟩,⟨Z3258,(R Z7145 u44 44),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3555,(R Z7616 u44 44),(R u65 Z30 65)⟩,⟨(R u93 Z1082 93),Z4450,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1850,Z5442,Z1850,Z1850⟩,⟨(R u49 Z2576 49),Z6524,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3793,(R Z7799 u44 44),(R u1 Z207 1)⟩,⟨Z1321,Z4732,Z1321,Z1321⟩,⟨Z1999,(R Z5725 u103 103),Z1999,Z1999⟩,⟨(R Z2809 u56 56),(R Z6644 u44 44),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R u76 Z498 76),(R (R Z4010 u8 8) u72 72),(R u76 Z498 76),(R u76 Z498 76)⟩,⟨(R u29 Z1473 29),(R (R (R Z4841 u8 8) u72 72) u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2233,(R Z6074 u44 44),Z2233,Z2233⟩,⟨Z3037,(R Z6862 u64 64),Z3037,Z3037⟩⟩,⟨⟨(R u80 Z819 80),(R Z4212 u79 79),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u80 Z1642 80),Z5137,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R (R (R Z2456 u44 44) u46 46) u64 64),Z6270,(R (R (R Z2456 u44 44) u46 46) u64 64),(R (R (R Z2456 u44 44) u46 46) u64 64)⟩,⟨Z3318,(R Z7258 u44 44),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3632,(R Z7722 u64 64),(R u65 Z64 65)⟩,⟨Z1138,Z4509,Z1138,Z1138⟩,⟨Z1868,(R Z5473 u103 103),Z1868,Z1868⟩,⟨(R u113 Z2614 113),Z6554,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z283,Z3859,(R (R Z7822 u44 44) u64 64),Z283⟩,⟨Z1356,(R (R (R Z4770 u8 8) u72 72) u79 79),Z1356,Z1356⟩,⟨(R u45 Z2089 45),Z5954,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u120 Z2872 120),Z6674,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R u76 Z541 76),(R (R Z4028 u8 8) u72 72),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u93 Z1496 93),(R (R Z4863 u8 8) u72 72),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u76 Z2283 76),Z6118,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨(R u60 Z3067 60),Z6950,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R Z904 u20 20),Z4319,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1729,(R Z5215 u79 79),Z1729,Z1729⟩,⟨(R u49 Z2490 49),(R Z6374 u44 44),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3357,(R Z7370 u44 44),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3684,Z7745,(R u1 Z101 1)⟩,⟨(R u24 Z1158 24),(R Z4558 u103 103),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R Z1946 u46 46),Z5553,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u113 Z2713 113),Z6582,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z320,Z3883,Z320,Z320⟩,⟨Z1394,(R (R Z4803 u8 8) u72 72),Z1394,Z1394⟩,⟨Z2170,Z5996,Z2170,Z2170⟩,⟨(R u113 Z2933 113),Z6704,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4130,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u93 Z1528 93),(R (R Z4888 u8 8) u72 72),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2323 109),(R Z6166 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z7017 u44 44),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨Z962,Z4362,Z962,Z962⟩,⟨Z1762,(R (R Z5250 u79 79) u103 103),Z1762,Z1762⟩,⟨(R u113 Z2512 113),Z6412,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3452,(R Z7532 u44 44),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3503,(R Z7565 u64 64),(R u1 Z18 1)⟩,⟨(R (R u84 Z1036 84) u88 88),Z4426,(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨Z1825,(R Z5302 u79 79),Z1825,Z1825⟩,⟨(R u113 Z2549 113),Z6498,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R (R (R Z166 u8 8) u12 12) u20 20),Z3758,(R Z7777 u44 44),(R (R (R Z166 u8 8) u12 12) u20 20)⟩,⟨(R u29 Z1255 29),Z4656,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1980,Z5658,Z1980,Z1980⟩,⟨(R u120 Z2775 120),Z6620,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨Z469,(R (R Z3998 u8 8) u72 72),Z469,Z469⟩,⟨(R u84 Z1441 84),(R (R Z4827 u8 8) u72 72),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R Z2210 u44 44),Z6038,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R Z2995 u124 124),Z6844,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R (R Z695 u16 16) u46 46),Z4187,(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨(R u29 Z1569 29),Z5101,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2386 45),Z6226,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3263,(R Z7153 u44 44),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3575,(R Z7690 u44 44),(R u1 Z36 1)⟩,⟨(R u24 Z1096 24),Z4467,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1855,Z5452,Z1855,Z1855⟩,⟨(R u49 Z2586 49),(R Z6531 u64 64),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3811,Z7806,(R u65 Z232 65)⟩,⟨Z1329,(R (R Z4755 u8 8) u72 72),Z1329,Z1329⟩,⟨Z2032,Z5742,Z2032,Z2032⟩,⟨(R u120 Z2815 120),(R (R Z6651 u44 44) u64 64),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z502,(R (R Z4015 u8 8) u72 72),Z502,Z502⟩,⟨(R u93 Z1484 93),(R (R Z4847 u8 8) u72 72),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2238,Z6082,Z2238,Z2238⟩,⟨Z3043,(R (R Z6868 u44 44) u64 64),Z3043,Z3043⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4224 u79 79) u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1654 u88 88),Z5142,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),Z6280,(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3323,(R Z7275 u44 44),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3641,(R Z7732 u64 64),(R u65 Z68 65)⟩,⟨(R Z1143 u88 88),Z4517,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u45 Z1886 45),Z5493,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨Z2626,Z6562,Z2626,Z2626⟩⟩,⟨⟨Z293,Z3866,(R (R Z7829 u44 44) u64 64),Z293⟩,⟨Z1360,(R (R (R Z4774 u8 8) u72 72) u79 79),Z1360,Z1360⟩,⟨(R u109 Z2116 109),Z5962,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u120 Z2880 120),Z6681,(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨(R u76 Z548 76),(R (R Z4032 u8 8) u72 72),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨Z1500,(R (R Z4869 u8 8) u72 72),Z1500,Z1500⟩,⟨(R u45 Z2306 45),Z6134,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),(R Z6985 u44 44),(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩,⟨⟨(R u84 Z921 84),Z4331,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1734,(R Z5223 u79 79),Z1734,Z1734⟩,⟨(R u49 Z2495 49),Z6382,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3375,Z7390,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3691,(R Z7749 u44 44),(R u65 Z115 65)⟩,⟨Z1187,Z4568,Z1187,Z1187⟩,⟨Z1956,Z5598,Z1956,Z1956⟩,⟨(R u113 Z2726 113),Z6590,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z325 u8 8),Z3946,(R Z325 u8 8),(R Z325 u8 8)⟩,⟨Z1401,(R (R Z4807 u8 8) u72 72),Z1401,Z1401⟩,⟨Z2177,(R Z6004 u44 44),Z2177,Z2177⟩,⟨Z2946,(R Z6712 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),Z4136,(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨(R u93 Z1532 93),(R (R Z4896 u8 8) u72 72),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2328 109),Z6180,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3206,Z7029,Z3206,Z3206⟩⟩,⟨⟨(R u84 Z970 84),Z4372,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1787,(R Z5257 u79 79),Z1787,Z1787⟩,⟨(R u113 Z2516 113),Z6420,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3458,Z7537,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3522,(R Z7590 u44 44),(R u65 Z22 65)⟩,⟨(R (R u84 Z1040 84) u88 88),Z4436,(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨Z1834,Z5421,Z1834,Z1834⟩,⟨(R u113 Z2553 113),(R Z6508 u44 44),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u84 Z177 84),Z3762,(R (R Z7781 u44 44) u64 64),(R u84 Z177 84)⟩,⟨(R u93 Z1287 93),Z4675,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1987,Z5691,Z1987,Z1987⟩,⟨Z2779,(R Z6628 u64 64),Z2779,Z2779⟩⟩,⟨⟨(R Z480 u12 12),(R (R Z4002 u8 8) u72 72),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R u84 (R u76 Z1447 76) 84),(R (R Z4831 u8 8) u72 72),(R u84 (R u76 Z1447 76) 84),(R u84 (R u76 Z1447 76) 84)⟩,⟨Z2220,Z6052,Z2220,Z2220⟩,⟨Z2999,(R Z6849 u44 44),Z2999,Z2999⟩⟩,⟨⟨Z722,(R Z4197 u79 79),Z722,Z722⟩,⟨(R u93 Z1590 93),Z5108,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2396 45),Z6242,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨(R u120 Z3298 120),Z7165,(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3596,Z7702,(R u1 Z40 1)⟩,⟨(R u24 Z1107 24),(R Z4484 u103 103),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1859,Z5457,Z1859,Z1859⟩,⟨(R u49 Z2590 49),Z6538,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z247,Z3820,(R Z7811 u64 64),Z247⟩,⟨Z1348,(R (R Z4759 u8 8) u72 72),Z1348,Z1348⟩,⟨(R (R Z2056 u8 8) u56 56),Z5845,(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨(R u120 Z2822 120),Z6658,(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨Z512,(R (R (R Z4020 u8 8) u72 72) u103 103),Z512,Z512⟩,⟨(R u93 Z1488 93),(R (R (R Z4851 u8 8) u72 72) u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2269,Z6092,Z2269,Z2269⟩,⟨(R Z3047 u124 124),Z6874,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4234 u79 79),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5171 u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u80 Z2474 80),Z6350,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3333,Z7311,Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z87,Z3651,Z7736,Z87⟩,⟨(R Z1147 u88 88),Z4535,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u109 Z1917 109),(R Z5524 u103 103),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u120 (R u84 Z2661 84) 120),(R Z6567 u64 64),(R u120 (R u84 Z2661 84) 120),(R u120 (R u84 Z2661 84) 120)⟩⟩,⟨⟨(R Z297 u72 72),Z3875,Z7835,(R Z297 u72 72)⟩,⟨Z1369,(R (R (R Z4778 u8 8) u72 72) u79 79),Z1369,Z1369⟩,⟨Z2133,Z5976,Z2133,Z2133⟩,⟨(R u120 (R Z2889 u88 88) 120),(R Z6688 u64 64),(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R (R Z4044 u8 8) u72 72),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u29 Z1504 29),(R (R Z4875 u8 8) u72 72),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2315 109),(R Z6142 u44 44),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z7002 u44 44),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z926,Z4336,Z926,Z926⟩,⟨Z1749,(R Z5229 u79 79),Z1749,Z1749⟩,⟨(R u49 Z2502 49),Z6390,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3390,Z7513,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3716,Z7754,(R u65 Z125 65)⟩,⟨Z1194,Z4599,Z1194,Z1194⟩,⟨Z1962,Z5618,Z1962,Z1962⟩,⟨Z2754,(R Z6598 u64 64),Z2754,Z2754⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),(R (R (R Z3982 u8 8) u72 72) u79 79),(R (R (R Z350 u72 72) u79 79) u103 103),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨Z1407,(R (R Z4813 u8 8) u72 72),Z1407,Z1407⟩,⟨Z2182,Z6012,Z2182,Z2182⟩,⟨(R u60 Z2959 60),Z6743,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u76 Z615 76),Z4147,(R u76 Z615 76),(R u76 Z615 76)⟩,⟨(R u93 Z1536 93),(R Z5059 u79 79),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2359 109),Z6196,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3211,Z7087,Z3211,Z3211⟩⟩,⟨⟨Z980,Z4388,Z980,Z980⟩,⟨Z1799,(R Z5266 u79 79),Z1799,Z1799⟩,⟨Z2522,Z6428,Z2522,Z2522⟩,⟨Z3464,Z7541,Z3464,Z3464⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3491,(R Z7546 u44 44),(R u1 Z7 1)⟩,⟨(R u84 Z1023 84),Z4403,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1815,(R Z5284 u79 79),Z1815,Z1815⟩,⟨(R u49 Z2527 49),Z6440,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z130 65),Z3733,(R Z7767 u64 64),(R u65 Z130 65)⟩,⟨(R Z1199 u88 88),(R Z4624 u103 103),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1969,Z5645,Z1969,Z1969⟩,⟨Z2768,Z6606,Z2768,Z2768⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z3991 u8 8) u72 72),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1412,(R (R (R Z4818 u8 8) u72 72) u103 103),Z1412,Z1412⟩,⟨Z2187,Z6022,Z2187,Z2187⟩,⟨Z2982,Z6836,Z2982,Z2982⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4162,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1556 29),(R Z5071 u79 79),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2364 109),(R Z6208 u44 44),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3242,(R Z7130 u44 44),Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3547,(R Z7612 u44 44),(R u65 Z27 65)⟩,⟨(R u93 Z1070 93),Z4444,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1847,Z5433,Z1847,Z1847⟩,⟨(R u113 Z2558 113),Z6518,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z194,Z3773,(R Z7796 u64 64),Z194⟩,⟨Z1307,Z4703,Z1307,Z1307⟩,⟨Z1995,Z5719,Z1995,Z1995⟩,⟨Z2804,(R Z6638 u44 44),Z2804,Z2804⟩⟩,⟨⟨Z491,(R (R Z4007 u8 8) u72 72),Z491,Z491⟩,⟨(R u29 Z1469 29),(R (R Z4838 u8 8) u72 72),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2230,Z6068,Z2230,Z2230⟩,⟨(R u60 Z3009 60),Z6857,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4204 u79 79),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u24 Z1617 24),(R Z5130 u103 103),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u109 Z2420 109),Z6260,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u120 Z3310 120),(R Z7208 u44 44),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3618,(R Z7715 u44 44),(R u1 Z45 1)⟩,⟨Z1120,Z4492,Z1120,Z1120⟩,⟨Z1865,(R Z5465 u103 103),Z1865,Z1865⟩,⟨(R u113 Z2605 113),Z6548,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z270 u8 8),Z3830,(R Z7819 u44 44),(R Z270 u8 8)⟩,⟨Z1353,(R (R Z4766 u8 8) u72 72),Z1353,Z1353⟩,⟨(R (R Z2078 u72 72) u103 103),Z5931,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u120 Z2868 120),Z6668,(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨(R Z533 u12 12),(R (R Z4025 u8 8) u72 72),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u93 Z1493 93),(R (R Z4858 u8 8) u72 72),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u76 Z2277 76),Z6108,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R u60 Z3054 60),(R Z6883 u64 64),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z900,Z4314,Z900,Z900⟩,⟨Z1712,(R Z5211 u79 79),Z1712,Z1712⟩,⟨(R u80 Z2480 80),Z6368,(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3352,(R Z7346 u44 44),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3675,Z7742,(R u1 Z92 1)⟩,⟨(R u24 Z1154 24),Z4554,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1937,Z5542,Z1937,Z1937⟩,⟨(R u49 Z2687 49),(R Z6576 u44 44),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z315,Z3880,(R Z7848 u64 64),Z315⟩,⟨Z1382,(R (R Z4800 u8 8) u72 72),Z1382,Z1382⟩,⟨(R (R Z2158 u44 44) u46 46),Z5990,(R (R Z2158 u44 44) u46 46),(R (R Z2158 u44 44) u46 46)⟩,⟨(R u113 Z2921 113),(R Z6698 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u80 (R u76 Z598 76) 80),(R Z4122 u79 79),(R u80 (R u76 Z598 76) 80),(R u80 (R u76 Z598 76) 80)⟩,⟨(R u29 Z1509 29),(R (R (R Z4882 u8 8) u72 72) u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2320 109),Z6156,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3158,Z7011,Z3158,Z3158⟩⟩,⟨⟨(R Z958 u20 20),Z4348,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1759,(R Z5245 u79 79),Z1759,Z1759⟩,⟨(R u113 Z2509 113),(R Z6400 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3424,Z7523,Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3498,(R Z7550 u44 44),(R u1 Z13 1)⟩,⟨(R u84 Z1030 84),Z4422,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1821,(R (R Z5291 u79 79) u103 103),Z1821,Z1821⟩,⟨(R u49 Z2531 49),(R Z6448 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R (R Z163 u8 8) u12 12),Z3739,Z7774,(R (R Z163 u8 8) u12 12)⟩,⟨(R (R u24 (R (R Z1226 u8 8) u20 20) 24) u56 56),(R Z4632 u103 103),(R (R u24 (R (R Z1226 u8 8) u20 20) 24) u56 56),(R (R u24 (R (R Z1226 u8 8) u20 20) 24) u56 56)⟩,⟨Z1974,(R Z5655 u103 103),Z1974,Z1974⟩,⟨(R u120 Z2772 120),Z6614,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z455,(R (R Z3995 u8 8) u72 72),Z455,Z455⟩,⟨(R u60 Z1420 60),(R (R Z4824 u8 8) u72 72),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2205,(R Z6028 u64 64),Z2205,Z2205⟩,⟨Z2992,(R Z6841 u44 44),Z2992,Z2992⟩⟩,⟨⟨(R Z692 u16 16),Z4182,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1566 29),Z5093,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2383 45),Z6218,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3259,Z7147,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3563,(R (R Z7617 u44 44) u64 64),(R u65 Z31 65)⟩,⟨(R u93 Z1083 93),Z4462,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1852,Z5443,Z1852,Z1852⟩,⟨(R u49 Z2577 49),Z6526,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3794,(R Z7800 u44 44),(R u65 Z221 65)⟩,⟨Z1322,(R (R (R Z4751 u8 8) u72 72) u79 79),Z1322,Z1322⟩,⟨Z2001,(R Z5730 u103 103),Z2001,Z2001⟩,⟨(R Z2810 u56 56),(R Z6646 u44 44),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R u76 Z499 76),(R (R Z4011 u8 8) u72 72),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u29 Z1475 29),(R (R Z4842 u8 8) u72 72),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2235,(R Z6076 u44 44),Z2235,Z2235⟩,⟨Z3038,(R Z6863 u44 44),Z3038,Z3038⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),(R Z4216 u79 79),(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u80 Z1644 80),Z5139,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R (R (R Z2457 u16 16) u44 44) u46 46),Z6272,(R (R (R Z2457 u16 16) u44 44) u46 46),(R (R (R Z2457 u16 16) u44 44) u46 46)⟩,⟨Z3319,(R Z7265 u44 44),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3633,Z7724,(R u65 Z65 65)⟩,⟨Z1139,Z4510,Z1139,Z1139⟩,⟨Z1869,Z5474,Z1869,Z1869⟩,⟨(R u113 Z2615 113),Z6556,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z290,Z3860,(R Z7824 u44 44),Z290⟩,⟨Z1357,(R (R (R Z4771 u8 8) u72 72) u79 79),Z1357,Z1357⟩,⟨(R u45 Z2090 45),Z5956,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u120 Z2874 120),Z6676,(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨(R u76 Z542 76),(R (R Z4029 u8 8) u72 72),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u93 Z1497 93),(R (R Z4866 u8 8) u72 72),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u76 Z2286 76),Z6126,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R (R u60 (R Z3073 u44 44) 60) u64 64),Z6951,(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩⟩,⟨⟨(R Z906 u20 20),Z4320,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1730,(R Z5216 u79 79),Z1730,Z1730⟩,⟨(R u49 Z2491 49),(R Z6376 u44 44),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3359,(R Z7376 u64 64),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3688,Z7746,(R u1 Z102 1)⟩,⟨Z1167,(R Z4560 u103 103),Z1167,Z1167⟩,⟨(R Z1948 u46 46),Z5588,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u113 Z2714 113),Z6584,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z321 u8 8),Z3885,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1395,(R (R Z4804 u8 8) u72 72),Z1395,Z1395⟩,⟨Z2171,Z5998,Z2171,Z2171⟩,⟨(R u113 Z2934 113),(R Z6706 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),Z4133,(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨(R u93 Z1529 93),(R (R Z4889 u8 8) u72 72),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2324 109),(R Z6168 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3195,(R Z7019 u44 44),Z3195,Z3195⟩⟩,⟨⟨(R u84 Z967 84),Z4364,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1763,(R Z5251 u79 79),Z1763,Z1763⟩,⟨(R u113 Z2513 113),Z6414,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3454,Z7534,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3505,(R Z7581 u44 44),(R u65 Z19 65)⟩,⟨(R (R u84 Z1037 84) u88 88),Z4427,(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨Z1828,(R Z5312 u79 79),Z1828,Z1828⟩,⟨(R u113 Z2550 113),Z6500,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R (R (R Z167 u8 8) u12 12) u20 20),Z3759,(R Z7778 u44 44),(R (R (R Z167 u8 8) u12 12) u20 20)⟩,⟨Z1278,Z4666,Z1278,Z1278⟩,⟨Z1983,Z5661,Z1983,Z1983⟩,⟨(R u120 Z2776 120),Z6622,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z476,(R (R Z3999 u8 8) u72 72),Z476,Z476⟩,⟨(R u76 Z1442 76),(R (R Z4828 u8 8) u72 72),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R Z2211 u44 44),Z6046,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R Z2996 u124 124),Z6846,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u80 Z708 80),Z4188,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1580 93),Z5103,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2393 45),(R Z6232 u64 64),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R u120 Z3292 120),(R Z7154 u44 44),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3589,Z7694,(R u1 Z37 1)⟩,⟨(R u24 Z1098 24),Z4471,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z1856,Z5453,Z1856,Z1856⟩,⟨(R u49 Z2587 49),(R Z6532 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3813,(R Z7807 u64 64),(R u65 Z233 65)⟩,⟨Z1330,(R (R Z4756 u8 8) u72 72),Z1330,Z1330⟩,⟨Z2035,Z5752,Z2035,Z2035⟩,⟨(R u120 Z2817 120),(R (R Z6652 u44 44) u64 64),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z503,(R (R Z4016 u8 8) u72 72),Z503,Z503⟩,⟨(R u93 Z1485 93),(R (R Z4848 u8 8) u72 72),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2239,Z6086,Z2239,Z2239⟩,⟨Z3044,Z6869,Z3044,Z3044⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4226 u79 79),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5146,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u80 Z2468 80),Z6286,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3325,Z7285,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3642,Z7733,(R u65 Z69 65)⟩,⟨(R Z1144 u88 88),(R Z4521 u103 103),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1894,Z5508,Z1894,Z1894⟩,⟨Z2628,Z6564,Z2628,Z2628⟩⟩,⟨⟨(R Z294 u72 72),Z3868,(R Z7830 u44 44),(R Z294 u72 72)⟩,⟨Z1363,(R (R (R Z4775 u8 8) u72 72) u79 79),Z1363,Z1363⟩,⟨(R u109 Z2121 109),Z5966,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u120 Z2883 120),Z6682,(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨Z554,(R (R Z4041 u8 8) u72 72),Z554,Z554⟩,⟨(R u29 Z1501 29),(R (R Z4870 u8 8) u72 72),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R u45 Z2312 45) u46 46),Z6136,(R (R u45 Z2312 45) u46 46),(R (R u45 Z2312 45) u46 46)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6991 u64 64),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u84 Z922 84),Z4332,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1735,(R Z5224 u79 79),Z1735,Z1735⟩,⟨(R u49 Z2497 49),Z6384,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3382,Z7492,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3708,(R Z7750 u44 44),(R u65 Z116 65)⟩,⟨Z1191,Z4588,Z1191,Z1191⟩,⟨Z1957,Z5603,Z1957,Z1957⟩,⟨Z2731,Z6592,Z2731,Z2731⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),(R (R Z3978 u8 8) u72 72),(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨Z1403,(R (R Z4808 u8 8) u72 72),Z1403,Z1403⟩,⟨Z2178,Z6006,Z2178,Z2178⟩,⟨(R u60 Z2947 60),Z6721,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R u80 (R u76 Z609 76) 80),Z4138,(R u80 (R u76 Z609 76) 80),(R u80 (R u76 Z609 76) 80)⟩,⟨(R u93 Z1533 93),(R (R Z4897 u8 8) u72 72),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2356 109),Z6182,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3207,(R Z7035 u64 64),Z3207,Z3207⟩⟩,⟨⟨(R u84 Z971 84),Z4373,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1788,(R (R Z5260 u79 79) u103 103),Z1788,Z1788⟩,⟨(R u113 Z2518 113),(R Z6422 u44 44),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3460,(R Z7538 u64 64),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3528,(R Z7598 u44 44),(R u65 Z23 65)⟩,⟨(R (R u84 Z1041 84) u88 88),(R Z4439 u103 103),(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨Z1837,Z5422,Z1837,Z1837⟩,⟨(R u113 Z2554 113),Z6510,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u84 (R u76 Z181 76) 84),Z3763,(R Z7786 u64 64),(R u84 (R u76 Z181 76) 84)⟩,⟨(R u93 Z1292 93),Z4686,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1989,Z5707,Z1989,Z1989⟩,⟨Z2780,(R Z6630 u44 44),Z2780,Z2780⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z4003 u8 8) u72 72),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u84 Z1450 84),(R (R Z4832 u8 8) u72 72),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2223,Z6058,Z2223,Z2223⟩,⟨(R u60 Z3000 60),Z6850,(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩,⟨⟨Z741,(R Z4198 u79 79),Z741,Z741⟩,⟨(R u93 Z1592 93),Z5109,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2397 45),Z6252,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨(R u120 Z3299 120),(R Z7169 u64 64),(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3613,(R Z7705 u44 44),(R u1 Z41 1)⟩,⟨(R u24 Z1108 24),Z4487,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1860,Z5458,Z1860,Z1860⟩,⟨(R u49 Z2591 49),Z6540,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z255,Z3821,(R Z7814 u64 64),Z255⟩,⟨Z1349,(R (R (R Z4760 u8 8) u72 72) u103 103),Z1349,Z1349⟩,⟨Z2067,Z5852,Z2067,Z2067⟩,⟨Z2828,Z6660,Z2828,Z2828⟩⟩,⟨⟨Z524,(R (R Z4021 u8 8) u72 72),Z524,Z524⟩,⟨(R u93 Z1489 93),(R (R Z4852 u8 8) u72 72),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2270,Z6094,Z2270,Z2270⟩,⟨(R Z3048 u124 124),Z6875,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4246 u79 79),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5192,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u80 Z2476 80),Z6352,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3335,Z7312,Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z88,Z3656,Z7737,Z88⟩,⟨Z1148,Z4546,Z1148,Z1148⟩,⟨(R Z1920 u103 103),Z5525,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u120 Z2666 120),(R Z6568 u64 64),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z298,Z3876,(R Z7841 u64 64),Z298⟩,⟨Z1370,(R (R (R Z4779 u8 8) u72 72) u79 79),Z1370,Z1370⟩,⟨Z2136,Z5978,Z2136,Z2136⟩,⟨(R u120 (R Z2890 u88 88) 120),Z6690,(R u120 (R Z2890 u88 88) 120),(R u120 (R Z2890 u88 88) 120)⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z4045 u8 8) u72 72),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u29 Z1505 29),(R (R (R Z4876 u8 8) u72 72) u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2316 109),Z6146,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7004,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z927,(R Z4338 u103 103),Z927,Z927⟩,⟨Z1751,(R Z5230 u79 79),Z1751,Z1751⟩,⟨(R u49 Z2505 49),Z6392,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3412,Z7514,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3718,Z7757,(R u65 Z126 65)⟩,⟨(R Z1195 u88 88),Z4600,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1963,Z5619,Z1963,Z1963⟩,⟨(R Z2757 u56 56),(R Z6599 u64 64),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),(R (R (R Z3983 u8 8) u72 72) u79 79),(R (R (R Z351 u72 72) u79 79) u103 103),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨Z1408,(R (R Z4814 u8 8) u72 72),Z1408,Z1408⟩,⟨Z2183,Z6014,Z2183,Z2183⟩,⟨(R u60 Z2962 60),Z6774,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z618,Z4152,Z618,Z618⟩,⟨Z1552,(R Z5061 u79 79),Z1552,Z1552⟩,⟨(R u109 Z2360 109),Z6198,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R Z3232 u64 64),(R Z7088 u44 44),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z988,(R Z4390 u103 103),Z988,Z988⟩,⟨Z1800,(R Z5267 u79 79),Z1800,Z1800⟩,⟨(R u49 Z2523 49),Z6430,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3465,Z7542,Z3465,Z3465⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38940 ok38940)
