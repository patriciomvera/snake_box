import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s32433 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506497) (lf 135253218738246) (lf 57349)) (node (lf 1335331) (lf 9371657641756916432920) (lf 1335331) (lf 1335331)) (node (lf 8389140541) (lf 8855337969871575646252) (lf 8389140541) (lf 8389140541)) (node (lf 1925283) (lf 13153894427) (lf 1925283) (lf 1925283))) (node (node (lf 1122313) (lf 3162487) (lf 8560262136579375169606) (lf 1122313)) (node (lf 7046766601) (lf 10201563160) (lf 7046766601) (lf 7046766601)) (node (lf 12027664485213765386246) (lf 117659824472116) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1080992019110461640) (lf 1130533261190987832) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 10671480971) (lf 774708756708950046) (lf 10671480971) (lf 10671480971)) (node (lf 4362461229) (lf 6346436652957855711262) (lf 4362461229) (lf 4362461229)) (node (lf 62128917192777) (lf 14362312790) (lf 62128917192777) (lf 62128917192777)) (node (lf 9224480056519836713138) (lf 1130538762775740532) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 118208171532423) (lf 864791188510081078) (lf 118208171532423) (lf 118208171532423)) (node (lf 101717107859607) (lf 6715398561528040243240) (lf 101717107859607) (lf 101717107859607)) (node (lf 14564270233) (lf 10403037198) (lf 14564270233) (lf 14564270233)) (node (lf 3482023) (lf 7969732111551181389844) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1597579) (lf 3244363) (lf 17181818990) (lf 1597579)) (node (lf 95119098552453) (lf 94568200896536) (lf 95119098552453) (lf 95119098552453)) (node (lf 4362592287) (lf 8264952088618760306734) (lf 4362592287) (lf 4362592287)) (node (lf 16443580645) (lf 16846274670) (lf 16443580645) (lf 16443580645))) (node (node (lf 11342651529) (lf 3408255) (lf 11342651529) (lf 11342651529)) (node (lf 1044936279962468488) (lf 8855193845887406506012) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 57729259987013) (lf 9371810780636921724982) (lf 57729259987013) (lf 57729259987013)) (node (lf 13429734148749317144620) (lf 1098986071620747332) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 14161207443) (lf 774711505823563816) (lf 14161207443) (lf 14161207443)) (node (lf 3557187603) (lf 9371720695450234617886) (lf 3557187603) (lf 3557187603)) (node (lf 14564237461) (lf 16845438984) (lf 14564237461) (lf 14564237461)) (node (lf 140204310421687) (lf 17180983304) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 31337759285257) (lf 105561438289955) (lf 31337759285257) (lf 31337759285257)) (node (lf 35737953558553) (lf 8264961092519480180776) (lf 35737953558553) (lf 35737953558553)) (node (lf 8523620447) (lf 1130534357884059662) (lf 8523620447) (lf 8523620447)) (node (lf 3490067) (lf 7305658333195195957270) (lf 3490067) (lf 3490067)))) (node (node (node (lf 9463472261) (lf 3490139) (lf 7969885242734605287460) (lf 9463472261)) (node (lf 88859811120682653817520134) (lf 98966247473176) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 17114325167) (lf 8265105211006091182126) (lf 17114325167) (lf 17114325167)) (node (lf 7449927719) (lf 1130531060825522212) (lf 7449927719) (lf 7449927719))) (node (node (lf 1206988891270258692) (lf 864774695835664408) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 7315234829) (lf 95667980976156) (lf 7315234829) (lf 7315234829)) (node (lf 57729796874249) (lf 900825486912454720) (lf 57729796874249) (lf 57729796874249)) (node (lf 17114734831) (lf 1130538759688732742) (lf 17114734831) (lf 17114734831))) (node (node (lf 10537345173) (lf 878297596391964716) (lf 10537345173) (lf 10537345173)) (node (lf 93089501971846011145191444) (lf 100066161770526) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 103366625961301253300994070) (lf 1130538755527983112) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 14020088513050138345532) (lf 90169349013516) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 7969822186296669536392) (lf 15033172035) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 7084382990303170461848) (lf 123156577386536) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 53332690018385) (lf 1130531059751780372) (lf 53332690018385) (lf 53332690018385)) (node (lf 3522847) (lf 127554355527716) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1543626759) (lf 3228009) (lf 8707908139066776682552) (lf 1543626759)) (node (lf 22542605918217) (lf 8855337958876459368472) (lf 22542605918217) (lf 22542605918217)) (node (lf 680003) (lf 8855256909476329340980) (lf 680003) (lf 680003)) (node (lf 1908841) (lf 1130531060959739942) (lf 1908841) (lf 1908841))) (node (node (lf 11611119757) (lf 878296495806578716) (lf 11611119757) (lf 11611119757)) (node (lf 7449468967) (lf 864776898684125212) (lf 7449468967) (lf 7449468967)) (node (lf 1044953874296258696) (lf 1144019866925105216) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 62129722695761) (lf 1071975468972752984) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 47830836371463) (lf 864786796906020910) (lf 47830836371463) (lf 47830836371463)) (node (lf 9002857885867424645268) (lf 1008893186271871006) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1777753) (lf 85221547048972) (lf 1777753) (lf 1777753)) (node (lf 141304291786944) (lf 8560027918612425900046) (lf 141304291786944) (lf 141304291786944))) (node (node (lf 85837127663780156267462668) (lf 6198808653873847435288) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 2056381) (lf 7379508371979579588652) (lf 2056381) (lf 2056381)) (node (lf 827427) (lf 85222218137622) (lf 827427) (lf 827427)) (node (lf 3277107) (lf 108863999754296) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 548871) (lf 3195205) (lf 15972810832) (lf 548871)) (node (lf 417827) (lf 7895963151853741735960) (lf 417827) (lf 417827)) (node (lf 4094009373) (lf 8265105209906579554348) (lf 4094009373) (lf 4094009373)) (node (lf 1876069) (lf 13288824902) (lf 1876069) (lf 1876069))) (node (node (lf 9740205152082650513412) (lf 3342711) (lf 1071975465952673872) (lf 9740205152082650513412)) (node (lf 128104447402149) (lf 6346391615862070296604) (lf 128104447402149) (lf 128104447402149)) (node (lf 14430052551) (lf 1008905280899776564) (lf 14430052551) (lf 14430052551)) (node (lf 1080992019110232232) (lf 1130538758749208632) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 11745353871) (lf 963857187447791646) (lf 11745353871) (lf 11745353871)) (node (lf 7583834159) (lf 8264898036627138740254) (lf 7583834159) (lf 7583834159)) (node (lf 1761491) (lf 1080987064193646688) (lf 1761491) (lf 1761491)) (node (lf 1675403390463279156) (lf 6789077433839769534472) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 7895918115861830975622) (lf 1080963977066709046) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 135801968320663) (lf 8855220874082240544808) (lf 135801968320663) (lf 135801968320663)) (node (lf 104576584825608356753915930) (lf 1130494775464869902) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3211529) (lf 10066984982) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1089541) (lf 3211601) (lf 6789149506826970382372) (lf 1089541)) (node (lf 125906229502117) (lf 7084333434206809341976) (lf 125906229502117) (lf 125906229502117)) (node (lf 8523341879) (lf 7896026214343152943150) (lf 8523341879) (lf 8523341879)) (node (lf 15906676933) (lf 16509788278) (lf 15906676933) (lf 15906676933))) (node (node (lf 7379454317793297612932) (lf 1335363) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 3020251147) (lf 6420241642551826022428) (lf 3020251147) (lf 3020251147)) (node (lf 44535120453641) (lf 8265105215404137693238) (lf 44535120453641) (lf 44535120453641)) (node (lf 16175177957) (lf 140750642962500) (lf 16175177957) (lf 16175177957))) (node (node (lf 29139004497941) (lf 810740302842593320) (lf 29139004497941) (lf 29139004497941)) (node (lf 12148170899) (lf 95668115193886) (lf 12148170899) (lf 12148170899)) (node (lf 118761350267028) (lf 1130494775062216712) (lf 118761350267028) (lf 118761350267028)) (node (lf 1144050111280365782) (lf 7305793433487435923464) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 10330573028832560988180) (lf 13422362659) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 35737953443865) (lf 105564391079976) (lf 35737953443865) (lf 35737953443865)) (node (lf 8523603999) (lf 1130485979774369812) (lf 8523603999) (lf 8523603999)) (node (lf 3277079) (lf 140747555340310) (lf 3277079) (lf 3277079)))) (node (node (node (lf 10000375941) (lf 3408225) (lf 9076770951952484466724) (lf 10000375941)) (node (lf 127005338443943) (lf 8855256894083166552088) (lf 127005338443943) (lf 127005338443943)) (node (lf 1441187619047702584) (lf 8855446057362144362542) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 108203214782563847118569510) (lf 1130537657895387172) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 95118293049483) (lf 1080953530968047640) (lf 95118293049483) (lf 95118293049483)) (node (lf 130304812884133) (lf 7896017197248293535772) (lf 130304812884133) (lf 130304812884133)) (node (lf 128106595147973) (lf 117660629778496) (lf 128106595147973) (lf 128106595147973)) (node (lf 17114718439) (lf 138003205521488) (lf 17114718439) (lf 17114718439))) (node (node (lf 99516339626117) (lf 819749701120606252) (lf 99516339626117) (lf 99516339626117)) (node (lf 103916265447589) (lf 105563719991326) (lf 103916265447589) (lf 103916265447589)) (node (lf 122610110881943) (lf 10403020812) (lf 122610110881943) (lf 122610110881943)) (node (lf 115457101795695841518534718) (lf 82472901722126) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 253979) (lf 16107724912) (lf 253979) (lf 253979)) (node (lf 864792845361676440) (lf 1080956277868068904) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1585320401457348688) (lf 1130537656821645332) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3260709) (lf 135250937036836) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4764917767) (lf 3309933) (lf 891820483728162884) (lf 4764917767)) (node (lf 7046766631) (lf 8265105198911463276568) (lf 7046766631) (lf 7046766631)) (node (lf 1613893) (lf 7896071253637961613364) (lf 1613893) (lf 1613893)) (node (lf 13282160193960349040712) (lf 1098969578946330662) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 9961448981879698046982) (lf 963856087936163868) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 96218744414351) (lf 8855401011470265925660) (lf 96218744414351) (lf 96218744414351)) (node (lf 1933508) (lf 123158724870216) (lf 1933508) (lf 1933508)) (node (lf 13577312605488510992464) (lf 1130533264412213352) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 100615582834835) (lf 11678277678) (lf 100615582834835) (lf 100615582834835)) (node (lf 31339772698647) (lf 9372026940224896368670) (lf 31339772698647) (lf 31339772698647)) (node (lf 53332287234073) (lf 1044920335097200652) (lf 53332287234073) (lf 53332287234073)) (node (lf 141303352131776) (lf 1071934784022380558) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 846763051944411276) (lf 7895909108658213191704) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 2056383) (lf 810742499248603180) (lf 2056383) (lf 2056383)) (node (lf 106994141370981130044981282) (lf 1130533258909286422) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3408183) (lf 135252279214136) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1204357) (lf 3342661) (lf 135254426697816) (lf 1204357)) (node (lf 1466531) (lf 9371702677753190219800) (lf 1466531) (lf 1466531)) (node (lf 12953559213) (lf 123156845821996) (lf 12953559213) (lf 12953559213)) (node (lf 7047258149) (lf 14496235547) (lf 7047258149) (lf 7047258149))) (node (node (lf 10268778631) (lf 3375485) (lf 1062977062656868432) (lf 10268778631)) (node (lf 101716168319113) (lf 8264852999531353325596) (lf 101716168319113) (lf 101716168319113)) (node (lf 118210990497927) (lf 9372026952319524274228) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040960235) (lf 138001863278660) (lf 16040960235) (lf 16040960235))) (node (node (lf 9530605704) (lf 10940039198) (lf 9530605704) (lf 9530605704)) (node (lf 7583834153) (lf 9371702681051725103134) (lf 7583834153) (lf 7583834153)) (node (lf 14430134419) (lf 16107143280) (lf 14430134419) (lf 14430134419)) (node (lf 134706416615604) (lf 101164197019656) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 7896026205551422750854) (lf 13087719478) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 9076626847213796245654) (lf 7379508369780556333096) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2056403) (lf 1130512367651176462) (lf 2056403) (lf 2056403)) (node (lf 3178765) (lf 6125057705276382412822) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4630585349) (lf 3490135) (lf 8560036937906308562980) (lf 4630585349)) (node (lf 8412526037914533249156) (lf 95667712540696) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12953575607) (lf 8265006131814288850990) (lf 12953575607) (lf 12953575607)) (node (lf 15369543845) (lf 2097403) (lf 15369543845) (lf 15369543845))) (node (node (lf 9597722763) (lf 878288798956634136) (lf 9597722763) (lf 9597722763)) (node (lf 15772000427) (lf 8855211860285916020764) (lf 15772000427) (lf 15772000427)) (node (lf 48933703852101) (lf 9371909859828724056118) (lf 48933703852101) (lf 48933703852101)) (node (lf 1080994218402152620) (lf 1130522267014070342) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 86321931657363) (lf 1008898686447255592) (lf 86321931657363) (lf 86321931657363)) (node (lf 16308920467) (lf 8264952079822667284510) (lf 16308920467) (lf 16308920467)) (node (lf 1761367) (lf 1130512367248523272) (lf 1761367) (lf 1761367)) (node (lf 1144050110474928310) (lf 891787498379329544) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 119307280507017) (lf 109964250021960) (lf 119307280507017) (lf 119307280507017)) (node (lf 101717107974297) (lf 109962437656616) (lf 101717107974297) (lf 101717107974297)) (node (lf 15101321375) (lf 747682760227078164) (lf 15101321375) (lf 15101321375)) (node (lf 3375389) (lf 1153049058022850582) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13221666949) (lf 3514795) (lf 7969876236634862157862) (lf 13221666949)) (node (lf 6715398561535624495238) (lf 7379562404179991855128) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1153027620231151800) (lf 131953073193006) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15638257831) (lf 1130511269750145062) (lf 15638257831) (lf 15638257831))) (node (node (lf 11610988677) (lf 13087473688) (lf 11610988677) (lf 11610988677)) (node (lf 1062944631225090188) (lf 9371756723147742019612) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 128106595147913) (lf 123158187999296) (lf 128106595147913) (lf 128106595147913)) (node (lf 9372026984762366017710) (lf 130852286480464) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 6641530511650192507012) (lf 1080958476085461027) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 134702859460773) (lf 109961766567966) (lf 134702859460773) (lf 134702859460773)) (node (lf 135804653068439) (lf 747682759690207244) (lf 135804653068439) (lf 135804653068439)) (node (lf 9445881521099733975230) (lf 118756785979406) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1269907) (lf 1597564) (lf 1269907) (lf 1269907)) (node (lf 516147) (lf 1144006672785571880) (lf 516147) (lf 516147)) (node (lf 15101313240) (lf 16845553686) (lf 15101313240) (lf 15101313240)) (node (lf 3211559) (lf 108862791794726) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11208302727) (lf 3309935) (lf 1044942872669454404) (lf 11208302727)) (node (lf 3825541157) (lf 9371909843336049639448) (lf 3825541157) (lf 3825541157)) (node (lf 11953940559313576148996) (lf 9371810779537410097204) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 13282160193960348811304) (lf 140754334040102) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 11745222795) (lf 10469531676) (lf 11745222795) (lf 11745222795)) (node (lf 131403384938639) (lf 8855446047466539712540) (lf 131403384938639) (lf 131403384938639)) (node (lf 15839297676) (lf 1144024264971616328) (lf 15839297676) (lf 15839297676)) (node (lf 141303419347177) (lf 1130538761970434152) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 118208171548823) (lf 963869287243235380) (lf 118208171548823) (lf 118208171548823)) (node (lf 65424633159703) (lf 6420241649148895789096) (lf 65424633159703) (lf 65424633159703)) (node (lf 15101272279) (lf 1130534357749841932) (lf 15101272279) (lf 15101272279)) (node (lf 3219847) (lf 91269397528596) (lf 3219847) (lf 3219847))) (node (node (lf 10551960982613777399830) (lf 9371648634557661675544) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1400987) (lf 100067101294636) (lf 1400987) (lf 1400987)) (node (lf 1876163) (lf 11006148635) (lf 1876163) (lf 1876163)) (node (lf 3277113) (lf 118760409858116) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1335431) (lf 3260743) (lf 134156257230956) (lf 1335431)) (node (lf 88255274414894044227608610) (lf 7379472332187444281368) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 12684992669) (lf 9372026947921477763116) (lf 12684992669) (lf 12684992669)) (node (lf 7852564549) (lf 16846225512) (lf 7852564549) (lf 7852564549))) (node (node (lf 11342520453) (lf 3506557) (lf 140753998102608) (lf 11342520453)) (node (lf 828755251310133384) (lf 6346436651858344083484) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 8486466154191170060422) (lf 7379562420672666271798) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 68727060930667) (lf 1130531062973005892) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1543675923) (lf 86869740642334) (lf 1543675923) (lf 1543675923)) (node (lf 1369155863667130408) (lf 7379472335485979164702) (lf 1369155863667130408) (lf 1369155863667130408)) (node (lf 16443400389) (lf 1130481580922486792) (lf 16443400389) (lf 16443400389)) (node (lf 69826975031351) (lf 127552476479496) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 48929945346069) (lf 1080969474624847936) (lf 48929945346069) (lf 48929945346069)) (node (lf 35737953558581) (lf 9371756729744811786280) (lf 35737953558581) (lf 35737953558581)) (node (lf 6510321693) (lf 1130522263255973902) (lf 6510321693) (lf 6510321693)) (node (lf 3162383) (lf 8560027923010472411158) (lf 3162383) (lf 3162383)))) (node (node (node (lf 2483200005) (lf 3277145) (lf 8560118002699601379364) (lf 2483200005)) (node (lf 56628003282983) (lf 7379508360984463310872) (lf 56628003282983) (lf 56628003282983)) (node (lf 12819292335) (lf 7896107279136445759534) (lf 12819292335) (lf 12819292335)) (node (lf 7047274567) (lf 882795697320525860) (lf 7047274567) (lf 7047274567))) (node (node (lf 1206980094170578948) (lf 819744752580083736) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 7315234859) (lf 7084333436405832597532) (lf 7315234859) (lf 7315234859)) (node (lf 48933166948361) (lf 12214829110) (lf 48933166948361) (lf 48933166948361)) (node (lf 13503521126143666995246) (lf 1071965573368102982) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 10537312403) (lf 92369916493864) (lf 10537312403) (lf 10537312403)) (node (lf 31339638464533) (lf 9371756724247253647390) (lf 31339638464533) (lf 31339638464533)) (node (lf 48934106488855) (lf 1130531058946473992) (lf 48934106488855) (lf 48934106488855)) (node (lf 2089211) (lf 8560262102494514708488) (lf 2089211) (lf 2089211))) (node (node (lf 119309428007049) (lf 14362001475) (lf 119309428007049) (lf 119309428007049)) (node (lf 106115288703145) (lf 8855401018067335692328) (lf 106115288703145) (lf 106115288703145)) (node (lf 2089183) (lf 1130511268542185492) (lf 2089183) (lf 2089183)) (node (lf 3359007) (lf 107763145932836) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1006706695) (lf 3342691) (lf 1153049059096592422) (lf 1006706695)) (node (lf 8486322024707295297670) (lf 105563317338136) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 140750441906360) (lf 1144009971320455214) (lf 140750441906360) (lf 140750441906360)) (node (lf 16577781959) (lf 137999850012710) (lf 16577781959) (lf 16577781959))) (node (node (lf 1417357) (lf 1143997876691820568) (lf 1417357) (lf 1417357)) (node (lf 1433647) (lf 819740902410338332) (lf 1433647) (lf 1433647)) (node (lf 128107668906121) (lf 1080969472007602240) (lf 128107668906121) (lf 128107668906121)) (node (lf 7584211053) (lf 17181925456) (lf 7584211053) (lf 7584211053))) (node (node (lf 47830836387863) (lf 13087637548) (lf 47830836387863) (lf 47830836387863)) (node (lf 9002857885867424759972) (lf 963857189998084126) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9076798002144061571222) (lf 882790748511567884) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 141304358904001) (lf 6789140487533087719438) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 51129237020685) (lf 139648916504700) (lf 51129237020685) (lf 51129237020685)) (node (lf 1564861) (lf 8855220876281263800364) (lf 1564861) (lf 1564861)) (node (lf 843877) (lf 882790749182656534) (lf 843877) (lf 843877)) (node (lf 3326247) (lf 130853024677926) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13355835527) (lf 3178869) (lf 8781623064364780814404) (lf 13355835527)) (node (lf 57728185999397) (lf 9371954879332323426328) (lf 57728185999397) (lf 57728185999397)) (node (lf 1876165) (lf 900818889842688052) (lf 1876165) (lf 1876165)) (node (lf 128108608430249) (lf 138001057972280) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 1171591) (lf 107212853706780) (lf 1171591) (lf 1171591)) (node (lf 1071961176664260750) (lf 9372026939125384740892) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14899789966) (lf 9371954913417183887446) (lf 14899789966) (lf 14899789966)) (node (lf 140753663525096) (lf 1130537662861443182) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 100615985488019) (lf 98964368547892) (lf 100615985488019) (lf 100615985488019)) (node (lf 93696104730988573316399126) (lf 8855211866882985787432) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 123709622509721) (lf 1130538755796418572) (lf 123709622509721) (lf 123709622509721)) (node (lf 3350935) (lf 129752305074196) (lf 3350935) (lf 3350935))) (node (node (lf 999886538786652302) (lf 7895918115857467949080) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1548349) (lf 105564659515436) (lf 1548349) (lf 1548349)) (node (lf 1892547) (lf 11141341222) (lf 1892547) (lf 1892547)) (node (lf 3522875) (lf 13288210502) (lf 3522875) (lf 3522875)))))) (node (node (node (node (node (lf 90117) (lf 3522881) (lf 17181491270) (lf 90117)) (node (lf 303139) (lf 6641584554839210524696) (lf 303139) (lf 303139)) (node (lf 4094074925) (lf 109962706092076) (lf 4094074925) (lf 4094074925)) (node (lf 1990851) (lf 13154607172) (lf 1990851) (lf 1990851))) (node (node (lf 40134926082057) (lf 3252619) (lf 1153040265150922822) (lf 40134926082057)) (node (lf 57728185999369) (lf 139648178307096) (lf 57728185999369) (lf 57728185999369)) (node (lf 12027736542807803314182) (lf 963869284625989684) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1080992019110461608) (lf 1071957876786708536) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 11745222795) (lf 819744752982736926) (lf 11745222795) (lf 11745222795)) (node (lf 7583686701) (lf 6420223629252828135454) (lf 7583686701) (lf 7583686701)) (node (lf 184725470322760) (lf 139652339056726) (lf 184725470322760) (lf 184725470322760)) (node (lf 2007157) (lf 140754334695542) (lf 2007157) (lf 2007157))) (node (node (lf 118209782210711) (lf 900819991971561526) (lf 118209782210711) (lf 118209782210711)) (node (lf 135802102669479) (lf 7084333443002902364200) (lf 135802102669479) (lf 135802102669479)) (node (lf 1008925627905540248) (lf 16845488142) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3514795) (lf 90170020102166) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1335443) (lf 3293515) (lf 135256305746036) (lf 1335443)) (node (lf 125905692598437) (lf 774702707113295896) (lf 125905692598437) (lf 125905692598437)) (node (lf 8523358271) (lf 98967723868206) (lf 8523358271) (lf 8523358271)) (node (lf 15638241477) (lf 16846323828) (lf 15638241477) (lf 15638241477))) (node (node (lf 13490135177) (lf 3441023) (lf 13490135177) (lf 13490135177)) (node (lf 1044936279962452104) (lf 92369446043676) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 40136939708425) (lf 7896107283534492270646) (lf 40136939708425) (lf 40136939708425)) (node (lf 16175177963) (lf 1130537660042870852) (lf 16175177963) (lf 16175177963))) (node (node (lf 7748434236364146507923) (lf 878296496611885096) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7717953587) (lf 7084333437505344225310) (lf 7717953587) (lf 7717953587)) (node (lf 16443449493) (lf 738675560167014408) (lf 16443449493) (lf 16443449493)) (node (lf 140204310323415) (lf 7305658325498614562824) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 48929945329673) (lf 105561438314560) (lf 48929945329673) (lf 48929945329673)) (node (lf 35737953542185) (lf 100066832859176) (lf 35737953542185) (lf 35737953542185)) (node (lf 6510338079) (lf 1130537656418992142) (lf 6510338079) (lf 6510338079)) (node (lf 3195157) (lf 7969822184643240591382) (lf 3195157) (lf 3195157)))) (node (node (node (lf 10000343173) (lf 3539291) (lf 8560181053094384680996) (lf 10000343173)) (node (lf 88859811120685952352403462) (lf 810731504132325400) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 17114325151) (lf 8855401021365870575662) (lf 17114325151) (lf 17114325151)) (node (lf 7986798663) (lf 1130533259848810532) (lf 7986798663) (lf 7986798663))) (node (node (lf 10537246859) (lf 900809545872900120) (lf 10537246859) (lf 10537246859)) (node (lf 130303739125925) (lf 783712105391308828) (lf 130303739125925) (lf 130303739125925)) (node (lf 57730333745161) (lf 9371846814931498893376) (lf 57730333745161) (lf 57730333745161)) (node (lf 140203907735727) (lf 140750777180230) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 99516071190661) (lf 810742494416699427) (lf 99516071190661) (lf 99516071190661)) (node (lf 93091568025198314593337380) (lf 7379562407478526738462) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 103367511432038939215151126) (lf 140747891343368) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2089087) (lf 129751768203276) (lf 2089087) (lf 2089087))) (node (node (lf 972878684850667656) (lf 15033983072) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 864792845495992472) (lf 1008898683830009896) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 12986944728738600517712) (lf 1130533258775068692) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3178789) (lf 129753378816036) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2617368583) (lf 3260777) (lf 1153051259327840312) (lf 2617368583)) (node (lf 57727112241189) (lf 109961363914776) (lf 57727112241189) (lf 57727112241189)) (node (lf 1614019) (lf 100067638165556) (lf 1614019) (lf 1614019)) (node (lf 62129454227529) (lf 1130533259983028262) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1171471) (lf 783715955829489692) (lf 1171471) (lf 1171471)) (node (lf 7449468943) (lf 109961632350236) (lf 7449468943) (lf 7449468943)) (node (lf 1044953874296242312) (lf 8855401035659521736776) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 7584194665) (lf 1130534362850115672) (lf 7584194665) (lf 7584194665))) (node (node (lf 47832447049751) (lf 900815593925050414) (lf 47832447049751) (lf 47832447049751)) (node (lf 1499191) (lf 9371954882630858309662) (lf 1499191) (lf 1499191)) (node (lf 53332287348809) (lf 137998105182220) (lf 53332287348809) (lf 53332287348809)) (node (lf 141304291655872) (lf 8781388847497343172622) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 86321998758028) (lf 6420169582758764707864) (lf 86321998758028) (lf 86321998758028)) (node (lf 1564851) (lf 8264952087519248678956) (lf 1564851) (lf 1564851)) (node (lf 942183) (lf 137998776270870) (lf 942183) (lf 942183)) (node (lf 3375413) (lf 12348686392) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 155659) (lf 3227973) (lf 16509747280) (lf 155659)) (node (lf 1351843) (lf 8264898033328603856920) (lf 1351843) (lf 1351843)) (node (lf 8389107757) (lf 117659287601196) (lf 8389107757) (lf 8389107757)) (node (lf 7315726437) (lf 16845946950) (lf 7315726437) (lf 7315726437))) (node (node (lf 79791760605869319544422404) (lf 3449251) (lf 1098997064119550032) (lf 79791760605869319544422404)) (node (lf 101716168335497) (lf 6420178592157042720796) (lf 101716168335497) (lf 101716168335497)) (node (lf 15503794375) (lf 9371954894725486215220) (lf 15503794375) (lf 15503794375)) (node (lf 1080992018976014504) (lf 891820488761327684) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 9597722761) (lf 1008895937332641822) (lf 9597722761) (lf 9597722761)) (node (lf 4362444841) (lf 8855193846986918133790) (lf 4362444841) (lf 4362444841)) (node (lf 1990867) (lf 15033401440) (lf 1990867) (lf 1990867)) (node (lf 1675407238955302964) (lf 7305586267904576503816) (lf 1675407238955302964) (lf 1675407238955302964))) (node (node (lf 7896026205551489900690) (lf 12214255651) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 7010591510958326464662) (lf 95668786282536) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1827027) (lf 1130504671069667342) (lf 1827027) (lf 1827027)) (node (lf 3227913) (lf 127553416003606) (lf 3227913) (lf 3227913)))) (node (node (node (lf 872488965) (lf 3244369) (lf 7231871364596804927524) (lf 872488965)) (node (lf 6641602578041397330052) (lf 7895990173451506008088) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4228243487) (lf 100067235512366) (lf 4228243487) (lf 4228243487)) (node (lf 15906676901) (lf 16846340214) (lf 15906676901) (lf 15906676901))) (node (node (lf 1138699) (lf 878287699444989976) (lf 1138699) (lf 1138699)) (node (lf 7181017131) (lf 6641602571436743295004) (lf 7181017131) (lf 7181017131)) (node (lf 57730333745223) (lf 8855401025763917086774) (lf 57730333745223) (lf 57730333745223)) (node (lf 132507057823917) (lf 108862053679174) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 29139004465157) (lf 810740296400142376) (lf 29139004465157) (lf 29139004465157)) (node (lf 16308936883) (lf 9371729702649489375262) (lf 16308936883) (lf 16308936883)) (node (lf 134154915823764) (lf 1130504670667014152) (lf 134154915823764) (lf 134154915823764)) (node (lf 1144050111280365750) (lf 882780299124572168) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 84122774184073) (lf 13423108168) (lf 84122774184073) (lf 84122774184073)) (node (lf 11511025036863824265240) (lf 9371810772940340330536) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 15101321431) (lf 9932333076) (lf 15101321431) (lf 15101321431)) (node (lf 3326231) (lf 8707836062781040951318) (lf 3326231) (lf 3326231)))) (node (node (node (lf 11074117765) (lf 3440993) (lf 8707908128071660404772) (lf 11074117765)) (node (lf 100616656707719) (lf 100065759117336) (lf 100616656707719) (lf 100616656707719)) (node (lf 141300197744825) (lf 123156980039726) (lf 141300197744825) (lf 141300197744825)) (node (lf 16040927463) (lf 140748495478820) (lf 16040927463) (lf 16040927463))) (node (node (lf 10537246859) (lf 10200834072) (lf 10537246859) (lf 10537246859)) (node (lf 130303739076749) (lf 8855247889082935050268) (lf 130303739076749) (lf 130303739076749)) (node (lf 110514274869385) (lf 963875881695756352) (lf 110514274869385) (lf 110514274869385)) (node (lf 140203773452463) (lf 127553751547984) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10537312389) (lf 864785690750451747) (lf 10537312389) (lf 10537312389)) (node (lf 101716973625493) (lf 864777998195752990) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804250415303) (lf 16845471756) (lf 135804250415303) (lf 135804250415303)) (node (lf 141304358953199) (lf 6051207674188580175886) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 221203) (lf 131952335093872) (lf 221203) (lf 221203)) (node (lf 516157) (lf 9372026945722454507560) (lf 516157) (lf 516157)) (node (lf 1585320401457315920) (lf 1130538756333289492) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3309861) (lf 17181212708) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4765048839) (lf 3162479) (lf 7969885260326791331908) (lf 4765048839)) (node (lf 31338833174537) (lf 8855401009271242670104) (lf 31338833174537) (lf 31338833174537)) (node (lf 1459221259681833026) (lf 8265006135112823734324) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 13282160193960349040680) (lf 1130537658029604902) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 1215997189164187654) (lf 963877533110681628) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 131403384971431) (lf 117658213859356) (lf 131403384971431) (lf 131403384971431)) (node (lf 1605772) (lf 131954818023496) (lf 1605772) (lf 1605772)) (node (lf 132507192107241) (lf 1071984265065775208) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 118207768879251) (lf 95668451377198) (lf 118207768879251) (lf 118207768879251)) (node (lf 65424767508519) (lf 10604216350) (lf 65424767508519) (lf 65424767508519)) (node (lf 1549291054346977352) (lf 1130531059214909452) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 3162371) (lf 6051207677487115059220) (lf 3162371) (lf 3162371))) (node (node (lf 1302559) (lf 8855139800492854706200) (lf 1302559) (lf 1302559)) (node (lf 1466539) (lf 9371756731943835041836) (lf 1466539) (lf 1466539)) (node (lf 1892581) (lf 1130534358420930582) (lf 1892581) (lf 1892581)) (node (lf 3424567) (lf 17181376568) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1335429) (lf 3162439) (lf 17181638744) (lf 1335429)) (node (lf 1351717) (lf 6420241640352802766872) (lf 1351717) (lf 1351717)) (node (lf 12953559197) (lf 9371954890327439704108) (lf 12953559197) (lf 12953559197)) (node (lf 7852630117) (lf 14496784472) (lf 7852630117) (lf 7852630117))) (node (node (lf 11342520455) (lf 3391869) (lf 1071984262045827152) (lf 11342520455)) (node (lf 128105521160357) (lf 8855148809891132719132) (lf 128105521160357) (lf 128105521160357)) (node (lf 15503909063) (lf 12080611380) (lf 15503909063) (lf 15503909063)) (node (lf 15906726059) (lf 972885282054144068) (lf 15906726059) (lf 15906726059))) (node (node (lf 1163404) (lf 10603749406) (lf 1163404) (lf 1163404)) (node (lf 1369129474180087848) (lf 6420241643651337650206) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 16309182611) (lf 139654083887216) (lf 16309182611) (lf 16309182611)) (node (lf 2023543) (lf 107761266884616) (lf 2023543) (lf 2023543))) (node (node (lf 1253401) (lf 100066497888310) (lf 1253401) (lf 1253401)) (node (lf 9076653869361651826838) (lf 7896017203845363302440) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1728667) (lf 85221681266702) (lf 1728667) (lf 1728667)) (node (lf 3195149) (lf 6789140491931134230550) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1409392645) (lf 3539287) (lf 1153012775078117412) (lf 1409392645)) (node (lf 8412526040113556504708) (lf 783709906368053272) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12953575599) (lf 8855301942174068244526) (lf 12953575599) (lf 12953575599)) (node (lf 1892455) (lf 747687708499165220) (lf 1892455) (lf 1892455))) (node (node (lf 765696608578928779) (lf 774708756306296856) (lf 765696608578928779) (lf 765696608578928779)) (node (lf 11745452171) (lf 94568469331996) (lf 11745452171) (lf 11745452171)) (node (lf 57729796874309) (lf 8855446061760190873654) (lf 57729796874309) (lf 57729796874309)) (node (lf 1957999) (lf 1044943975603830854) (lf 1957999) (lf 1957999))) (node (node (lf 99516071190675) (lf 1080956280485314600) (lf 99516071190675) (lf 99516071190675)) (node (lf 1482805) (lf 8855247890182446678046) (lf 1482805) (lf 1482805)) (node (lf 48934106587207) (lf 85221278613512) (lf 48934106587207) (lf 48934106587207)) (node (lf 9372058511608756486326) (lf 7969885227341442498568) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 119309428007063) (lf 1144024269602144328) (lf 119309428007063) (lf 119309428007063)) (node (lf 106115288719529) (lf 900812292772921384) (lf 106115288719529) (lf 106115288719529)) (node (lf 1827031) (lf 1130494775867523092) (lf 1827031) (lf 1827031)) (node (lf 3391773) (lf 1153056754604359702) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13221798021) (lf 3539297) (lf 972868784883367974) (lf 13221798021)) (node (lf 8486322024707362447522) (lf 7896071238244798824472) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1153027620231151800) (lf 1080959576402952238) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16577847527) (lf 891803996086911014) (lf 16577847527) (lf 16577847527))) (node (node (lf 1155205) (lf 89620399226904) (lf 1155205) (lf 1155205)) (node (lf 1062952877763674252) (lf 7084369465202851627036) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 128107668906181) (lf 1008911877969543232) (lf 128107668906181) (lf 128107668906181)) (node (lf 1974385) (lf 138004682096720) (lf 1974385) (lf 1974385))) (node (node (lf 1237015) (lf 1080958479508570156) (lf 1237015) (lf 1237015)) (node (lf 134702859460757) (lf 900806795214782494) (lf 134702859460757) (lf 134702859460757)) (node (lf 135804116066455) (lf 1130494775330652172) (lf 135804116066455) (lf 135804116066455)) (node (lf 9445881521099197104318) (lf 129751902421006) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1269899) (lf 17046986878) (lf 1269899) (lf 1269899)) (node (lf 516123) (lf 7084333445201925619756) (lf 516123) (lf 516123)) (node (lf 140752589668568) (lf 747682760361295894) (lf 140752589668568) (lf 140752589668568)) (node (lf 3227943) (lf 11140726822) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13355786375) (lf 3342703) (lf 140750642348100) (lf 13355786375)) (node (lf 2751766537) (lf 8855446045267516456984) (lf 2751766537) (lf 2751766537)) (node (lf 1646789) (lf 7896107282434980642868) (lf 1646789) (lf 1646789)) (node (lf 13282160193960214593576) (lf 882806692436803640) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 1171595) (lf 13087506460) (lf 1171595) (lf 1171595)) (node (lf 855780147877691534) (lf 123155772080156) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14966907023) (lf 8855446079352376918102) (lf 14966907023) (lf 14966907023)) (node (lf 132507124990184) (lf 1130534364192292972) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 100615582834823) (lf 12080930868) (lf 100615582834823) (lf 100615582834823)) (node (lf 93694038668630720082395158) (lf 6641602578033813061672) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14564384969) (lf 1098963530625744908) (lf 14564384969) (lf 14564384969)) (node (lf 3227907) (lf 101165002326036) (lf 3227907) (lf 3227907))) (node (node (lf 10551960982613777399822) (lf 6641539518842936737816) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 2056363) (lf 819749698503360556) (lf 2056363) (lf 2056363)) (node (lf 1876131) (lf 11007123492) (lf 1876131) (lf 1876131)) (node (lf 3359035) (lf 127556503011396) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1597575) (lf 3293511) (lf 135255768875116) (lf 1597575)) (node (lf 88255274378863047984037892) (lf 7895981166252251250712) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1564735) (lf 11543740460) (lf 1564735) (lf 1564735)) (node (lf 7852564517) (lf 15838961772) (lf 7852564517) (lf 7852564517))) (node (node (lf 13490004101) (lf 3539325) (lf 8781713156148537688168) (lf 13490004101)) (node (lf 1044936279962468516) (lf 7084306414808068325404) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1646665) (lf 8855301946572114755638) (lf 1646665) (lf 1646665)) (node (lf 68727060930661) (lf 1130533261996294212) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 3422724115) (lf 107212987924510) (lf 3422724115) (lf 3422724115)) (node (lf 1369155863667114024) (lf 8264916051025648255006) (lf 1369155863667114024) (lf 1369155863667114024)) (node (lf 14161584277) (lf 1130484879457419272) (lf 14161584277) (lf 14161584277)) (node (lf 13798700558169410289718) (lf 130851011411976) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 31337759301641) (lf 12886237248) (lf 31337759301641) (lf 31337759301641)) (node (lf 31339772813353) (lf 7084369471799921393704) (lf 31339772813353) (lf 31339772813353)) (node (lf 8389369885) (lf 1044920335231418382) (lf 8389369885) (lf 8389369885)) (node (lf 3211535) (lf 8781388851895389683734) (lf 3211535) (lf 3211535)))) (node (node (node (lf 4630683653) (lf 3342681) (lf 8707691955289546227748) (lf 4630683653)) (node (lf 88858040197222780681601030) (lf 7896017195049270280216) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12819292319) (lf 8855337970971087274030) (lf 12819292319) (lf 12819292319)) (node (lf 7047274535) (lf 1130512369127571492) (lf 7047274535) (lf 7047274535))) (node (node (lf 1206988890263601156) (lf 819738699561877528) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 59926403964941) (lf 7379481341585722294300) (lf 59926403964941) (lf 59926403964941)) (node (lf 57729259970569) (lf 139650191573046) (lf 57729259970569) (lf 57729259970569)) (node (lf 13503584177088541540398) (lf 1130534361642156102) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 12147925139) (lf 1144006675268616232) (lf 12147925139) (lf 12147925139)) (node (lf 64325255864357) (lf 7379517371482252951582) (lf 64325255864357) (lf 64325255864357)) (node (lf 65426915254295) (lf 1130533257969762312) (lf 65426915254295) (lf 65426915254295)) (node (lf 2056435) (lf 1153049057083326472) (lf 2056435) (lf 2056435))) (node (node (lf 828746454143238280) (lf 14362894422) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 106115288703129) (lf 117659019165736) (lf 106115288703129) (lf 106115288703129)) (node (lf 1826975) (lf 1130512368053829652) (lf 1826975) (lf 1826975)) (node (lf 3408159) (lf 108862657576996) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1543577607) (lf 3424615) (lf 7969876246530466807864) (lf 1543577607)) (node (lf 1384489) (lf 864774699660869656) (lf 1384489) (lf 1384489)) (node (lf 565315) (lf 7084369478396991160372) (lf 565315) (lf 565315)) (node (lf 16577781927) (lf 972868789379727398) (lf 16577781927) (lf 16577781927))) (node (node (lf 95118293049477) (lf 734173611149213724) (lf 95118293049477) (lf 95118293049477)) (node (lf 3154468903) (lf 9371765730346996776988) (lf 3154468903) (lf 3154468903)) (node (lf 1044953874296258756) (lf 9372026958916594040896) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 62129856913489) (lf 1044953871208480856) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 47832447000599) (lf 94566321848355) (lf 47832447000599) (lf 47832447000599)) (node (lf 9002857885867424759956) (lf 9371909846634584522782) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9076770979996205891734) (lf 1130511268005314572) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 141304358772929) (lf 7231862345302922264590) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 10478020865789331144716) (lf 139646433460291) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1548467) (lf 95669054717996) (lf 1548467) (lf 1548467)) (node (lf 876645) (lf 1130511268676403222) (lf 876645) (lf 876645)) (node (lf 3178801) (lf 135251071254566) (lf 3178801) (lf 3178801)))) (node (node (node (lf 11208417415) (lf 3195253) (lf 1153040265016705092) (lf 11208417415)) (node (lf 57727112224777) (lf 131951596797976) (lf 57727112224777) (lf 57727112224777)) (node (lf 1613957) (lf 9371846808334429126708) (lf 1613957) (lf 1613957)) (node (lf 132506789388457) (lf 1130522266074546232) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 11745353871) (lf 1144003926019784732) (lf 11745353871) (lf 11745353871)) (node (lf 1071961176664227982) (lf 10469998620) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 15973531790) (lf 131955757547606) (lf 15973531790) (lf 15973531790)) (node (lf 7986913395) (lf 1108016360619688046) (lf 7986913395) (lf 7986913395))) (node (node (lf 118208171532435) (lf 1144013269854748707) (lf 118208171532435) (lf 118208171532435)) (node (lf 101717107957927) (lf 94569274638376) (lf 101717107957927) (lf 101717107957927)) (node (lf 119311441666201) (lf 140747891376140) (lf 119311441666201) (lf 119311441666201)) (node (lf 3375365) (lf 130851816718356) (lf 3375365) (lf 3375365))) (node (node (lf 999903581552459926) (lf 8264852997332330070040) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4362575925) (lf 864785694777147436) (lf 4362575925) (lf 4362575925)) (node (lf 1892515) (lf 16845684774) (lf 1892515) (lf 1892515)) (node (lf 3350935) (lf 118760544075846) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 90119) (lf 3547567) (lf 14496235600) (lf 90119)) (node (lf 319523) (lf 7084306412609045069848) (lf 319523) (lf 319523)) (node (lf 4094074909) (lf 900814491796176940) (lf 4094074909) (lf 4094074909)) (node (lf 1990819) (lf 16845930564) (lf 1990819) (lf 1990819))) (node (node (lf 9740061028098481635332) (lf 3277175) (lf 1044953867785797712) (lf 9740061028098481635332)) (node (lf 101716168335525) (lf 1143997876692549656) (lf 101716168335525) (lf 101716168335525)) (node (lf 98531217821732469624815622) (lf 9371909858729212428340) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8855486620552901755048) (lf 1130534360702631992) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 10671480967) (lf 864777994370547742) (lf 10671480967) (lf 10671480967)) (node (lf 4362461225) (lf 7084306415907579953182) (lf 4362461225) (lf 4362461225)) (node (lf 184725470445649) (lf 1144031961553010774) (lf 184725470445649) (lf 184725470445649)) (node (lf 68727329415221) (lf 81372987424776) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 118209782145159) (lf 900827140072210486) (lf 118209782145159) (lf 118209782145159)) (node (lf 135802102669463) (lf 7379481348182792060968) (lf 135802102669463) (lf 135802102669463)) (node (lf 778333) (lf 738675560569667598) (lf 778333) (lf 778333)) (node (lf 3547567) (lf 101165136543766) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597587) (lf 3342667) (lf 17181868148) (lf 1597587)) (node (lf 99517145063557) (lf 9371720692151699734552) (lf 99517145063557) (lf 99517145063557)) (node (lf 4228309039) (lf 7084369475098456277038) (lf 4228309039) (lf 4228309039)) (node (lf 15638241445) (lf 16509747227) (lf 15638241445) (lf 15638241445))) (node (node (lf 13490266249) (lf 3506559) (lf 13490266249) (lf 13490266249)) (node (lf 1400875) (lf 756690507627036700) (lf 1400875) (lf 1400875)) (node (lf 48933703852103) (lf 8855337975369133785142) (lf 48933703852103) (lf 48933703852103)) (node (lf 132507057873069) (lf 1107993270875504708) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1220629) (lf 783718705078321192) (lf 1220629) (lf 1220629)) (node (lf 92487031301390908245950482) (lf 8264925058224903012382) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16443285653) (lf 1130493675550572552) (lf 16443285653) (lf 16443285653)) (node (lf 140204310323383) (lf 8560036922513145774088) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 48932092846101) (lf 107215269625920) (lf 48932092846101) (lf 48932092846101)) (node (lf 35737953542169) (lf 7896071247040891846696) (lf 35737953542169) (lf 35737953542169)) (node (lf 8523604055) (lf 1107970730014720014) (lf 8523604055) (lf 8523604055)) (node (lf 3277077) (lf 8560117995003019984918) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11074084997) (lf 3318163) (lf 8707755005684329529380) (lf 11074084997)) (node (lf 100617059377319) (lf 9371756720948718764056) (lf 100617059377319) (lf 100617059377319)) (node (lf 1581121) (lf 117659421818926) (lf 1581121) (lf 1581121)) (node (lf 7986798631) (lf 1071946881670430756) (lf 7986798631) (lf 7986798631))) (node (node (lf 11610988683) (lf 900803493190197272) (lf 11610988683) (lf 11610988683)) (node (lf 130303739125901) (lf 9371729701549977747484) (lf 130303739125901) (lf 130303739125901)) (node (lf 99135754527527676485861384) (lf 8265105220901695832128) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16175194287) (lf 140754334302278) (lf 16175194287) (lf 16175194287))) (node (node (lf 10268876933) (lf 810742501865848876) (lf 10268876933) (lf 10268876933)) (node (lf 101716973740197) (lf 8265006123018195828766) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311441748167) (lf 698139315498287116) (lf 119311441748167) (lf 119311441748167)) (node (lf 14093884496544902398014) (lf 135249326424076) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 972878684850651272) (lf 123156242071648) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 833265998702641304) (lf 9371954888128416448552) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 12986944728738600517712) (lf 1071941933398343700) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3195173) (lf 130852890460196) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4764852231) (lf 3309929) (lf 1153052358839484472) (lf 4764852231)) (node (lf 3825541159) (lf 900803496679899160) (lf 3825541159) (lf 3825541159)) (node (lf 1630403) (lf 9371765743541136310324) (lf 1630403) (lf 1630403)) (node (lf 57731139051561) (lf 1071947981182058534) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 25840603750411) (lf 819740898585133084) (lf 25840603750411) (lf 25840603750411)) (node (lf 25841409253391) (lf 900805695703154716) (lf 25841409253391) (lf 25841409253391)) (node (lf 1486246156182241290) (lf 117661166649416) (lf 1486246156182241290) (lf 1486246156182241290)) (node (lf 7584194641) (lf 1130537661385048152) (lf 7584194641) (lf 7584194641))) (node (node (lf 84023517546404981246148614) (lf 1008901984982138926) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 31339772796967) (lf 131951999451166) (lf 31339772796967) (lf 31339772796967)) (node (lf 53332287348761) (lf 972862741059141644) (lf 53332287348761) (lf 53332287348761)) (node (lf 1157564758318907584) (lf 9002749776382260445198) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 103364630364308) (lf 6641530511643681980440) (lf 103364630364308) (lf 103364630364308)) (node (lf 1564843) (lf 8855247897879028072492) (lf 1564843) (lf 1564843)) (node (lf 843843) (lf 1130522263792844822) (lf 843843) (lf 843843)) (node (lf 3391797) (lf 127555697705016) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260741) (lf 2097232) (lf 77978150488493595035746308)) (node (lf 1368227) (lf 92369177608216) (lf 1368227) (lf 1368227)) (node (lf 8389107741) (lf 963864886579478572) (lf 8389107741) (lf 8389107741)) (node (lf 7852597349) (lf 1269840) (lf 7852597349) (lf 7852597349))) (node (node (lf 9740205152083657170950) (lf 3187075) (lf 1108004263508508752) (lf 9740205152083657170950)) (node (lf 128105521160359) (lf 6715326497336932417564) (lf 128105521160359) (lf 128105521160359)) (node (lf 13490512007) (lf 131953475846196) (lf 13490512007) (lf 13490512007)) (node (lf 7449976939) (lf 1130512371275055172) (lf 7449976939) (lf 7449976939))) (node (node (lf 9530605704) (lf 1080953531370700830) (lf 9530605704) (lf 9530605704)) (node (lf 7583670313) (lf 92369580261406) (lf 7583670313) (lf 7583670313)) (node (lf 1728659) (lf 139653010145376) (lf 1728659) (lf 1728659)) (node (lf 16443662517) (lf 90169080578056) (lf 16443662517) (lf 16443662517))) (node (node (lf 7896026202252887867526) (lf 12215148598) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9076653869361651925158) (lf 9371729708147047514152) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2056415) (lf 882790748645785614) (lf 2056415) (lf 2056415)) (node (lf 3293449) (lf 135249997512726) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1409359877) (lf 3408215) (lf 7305658340891777351716) (lf 1409359877)) (node (lf 8412526040113757855906) (lf 8264925054926368129048) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8523341871) (lf 7379562416274619760686) (lf 8523341871) (lf 8523341871)) (node (lf 16443547845) (lf 2097179) (lf 16443547845) (lf 16443547845))) (node (node (lf 1006739467) (lf 734173610880778264) (lf 1006739467) (lf 1006739467)) (node (lf 11745468587) (lf 6715389547731715719196) (lf 11745468587) (lf 11745468587)) (node (lf 48933166964745) (lf 117659958689846) (lf 48933166964745) (lf 48933166964745)) (node (lf 16175177901) (lf 138001997496390) (lf 16175177901) (lf 16175177901))) (node (node (lf 10182728842672787832836) (lf 900812295390167080) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12282388627) (lf 7084360459103108497438) (lf 12282388627) (lf 12282388627)) (node (lf 134154513055892) (lf 882790748243132424) (lf 134154513055892) (lf 134154513055892)) (node (lf 1144050111280234678) (lf 7969876220142187741192) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 101715094462613) (lf 13422362691) (lf 101715094462613) (lf 101715094462613)) (node (lf 106115288719541) (lf 7896107275837910876200) (lf 106115288719541) (lf 106115288719541)) (node (lf 1843423) (lf 10403086356) (lf 1843423) (lf 1843423)) (node (lf 3424537) (lf 8781623039076013375510) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13221601413) (lf 3473761) (lf 8560118003799113007142) (lf 13221601413)) (node (lf 100617059360903) (lf 819738703387082776) (lf 100617059360903) (lf 100617059360903)) (node (lf 141300197728441) (lf 1008901982364893230) (lf 141300197728441) (lf 141300197728441)) (node (lf 16577798375) (lf 1130504672680280102) (lf 16577798375) (lf 16577798375))) (node (node (lf 11610988683) (lf 10939990040) (lf 11610988683) (lf 11610988683)) (node (lf 846771849111306380) (lf 98966515908636) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 128107668906183) (lf 9371909865326282195008) (lf 128107668906183) (lf 128107668906183)) (node (lf 16040911023) (lf 138004279394384) (lf 16040911023) (lf 16040911023))) (node (node (lf 12147990677) (lf 864785697394393132) (lf 12147990677) (lf 12147990677)) (node (lf 134702591025317) (lf 9371810767442782191646) (lf 134702591025317) (lf 134702591025317)) (node (lf 119311441649815) (lf 738675560435449868) (lf 119311441649815) (lf 119311441649815)) (node (lf 9445881521099734106334) (lf 90169483231246) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1286299) (lf 1335420) (lf 1286299) (lf 1286299)) (node (lf 499739) (lf 11275305000) (lf 499739) (lf 499739)) (node (lf 1585320401323098192) (lf 10066550806) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3326245) (lf 101166210285606) (lf 3326245) (lf 3326245)))) (node (node (node (lf 9597689991) (lf 3244399) (lf 1153030369411907652) (lf 9597689991)) (node (lf 57728185999399) (lf 117657945423896) (lf 57728185999399) (lf 57728185999399)) (node (lf 1459205866317692932) (lf 105565196386356) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 108807456308923179341512744) (lf 1107976778201088038) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1215997190170861574) (lf 1080971123422527516) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 105015105872015) (lf 963856090486456348) (lf 105015105872015) (lf 105015105872015)) (node (lf 15839297676) (lf 13422788680) (lf 15839297676) (lf 15839297676)) (node (lf 141303419363565) (lf 1130534363923857512) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 87421443301511) (lf 819754099167117364) (lf 87421443301511) (lf 87421443301511)) (node (lf 65424767508503) (lf 139648580960286) (lf 65424767508503) (lf 65424767508503)) (node (lf 1549287205854838808) (lf 1130533258238197772) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 3187075) (lf 8559964871516177481748) (lf 3187075) (lf 3187075))) (node (node (lf 10551816850382935736334) (lf 85772107743256) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1466523) (lf 7084369473998944649260) (lf 1466523) (lf 1466523)) (node (lf 1925349) (lf 1130537656955863062) (lf 1925349) (lf 1925349)) (node (lf 3178809) (lf 108864805060676) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 1597573) (lf 3211591) (lf 135255500439656) (lf 1597573)) (node (lf 29140078370853) (lf 6641602569237720039448) (lf 29140078370853) (lf 29140078370853)) (node (lf 12685058221) (lf 131952938975276) (lf 12685058221) (lf 12685058221)) (node (lf 7315693637) (lf 16846094424) (lf 7315693637) (lf 7315693637))) (node (node (lf 13490004103) (lf 3416479) (lf 140753058463824) (lf 13490004103)) (node (lf 128104447385737) (lf 86871887822876) (lf 128104447385737) (lf 128104447385737)) (node (lf 14430036103) (lf 139650057355316) (lf 14430036103) (lf 14430036103)) (node (lf 1126030764565946538) (lf 1130522266879852612) (lf 1126030764565946538) (lf 1126030764565946538))) (node (node (lf 1163400) (lf 13087522846) (lf 1163400) (lf 1163400)) (node (lf 11216124835161132335144) (lf 6641602572536254922782) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 14564352197) (lf 17046683772) (lf 14564352197) (lf 14564352197)) (node (lf 69826975260759) (lf 108860778528776) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 13745439023113) (lf 100063880175670) (lf 13745439023113) (lf 13745439023113)) (node (lf 9076653868811560468630) (lf 8264952085320225423400) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 137453853360282) (lf 137998239399950) (lf 137453853360282) (lf 137453853360282)) (node (lf 3244301) (lf 7231862349700968775702) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2483134469) (lf 3178841) (lf 7305739405685070168100) (lf 2483134469)) (node (lf 1368103) (lf 9371729699350954491928) (lf 1368103) (lf 1368103)) (node (lf 12953575583) (lf 105564793733166) (lf 12953575583) (lf 12953575583)) (node (lf 7449944167) (lf 1130494776941264932) (lf 7449944167) (lf 7449944167))) (node (node (lf 1155085) (lf 783715955561054232) (lf 1155085) (lf 1155085)) (node (lf 15772016811) (lf 774704906136551452) (lf 15772016811) (lf 15772016811)) (node (lf 44535120437257) (lf 123157516910646) (lf 44535120437257) (lf 44535120437257)) (node (lf 69826572574767) (lf 1130531063107223622) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10268876947) (lf 11275624488) (lf 10268876947) (lf 10268876947)) (node (lf 64324987412517) (lf 98966650126366) (lf 64324987412517) (lf 64324987412517)) (node (lf 48934106587159) (lf 137997836746760) (lf 48934106587159) (lf 48934106587159)) (node (lf 1024123) (lf 972852292208951304) (lf 1024123) (lf 1024123))) (node (node (lf 101715094446217) (lf 1080981571400237142) (lf 101715094446217) (lf 101715094446217)) (node (lf 106115288719513) (lf 9371846801737359360040) (lf 106115288719513) (lf 106115288719513)) (node (lf 17114587351) (lf 1130504671472320532) (lf 17114587351) (lf 17114587351)) (node (lf 3490077) (lf 91270471270436) (lf 3490077) (lf 3490077)))) (node (node (node (lf 7231862348606289805445) (lf 3228003) (lf 1071947978161913894) (lf 7231862348606289805445)) (node (lf 8486285992611741450374) (lf 8265006119719660945432) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 140750441922748) (lf 11677958190) (lf 140750441922748) (lf 140750441922748)) (node (lf 16040911047) (lf 1130512369261789222) (lf 16040911047) (lf 16040911047))) (node (node (lf 11611119757) (lf 83571205759000) (lf 11611119757) (lf 11611119757)) (node (lf 8707709974640019669132) (lf 7896026204447548293148) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 119310502109321) (lf 9371954901322555981888) (lf 119310502109321) (lf 119310502109321)) (node (lf 62129856946281) (lf 138005084799056) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 17044108140563) (lf 11543085091) (lf 17044108140563) (lf 17044108140563)) (node (lf 134702322458773) (lf 8265105202209998159902) (lf 134702322458773) (lf 134702322458773)) (node (lf 9076798002144061571270) (lf 828747552983023628) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9408965512754617893054) (lf 135249460641806) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1286173) (lf 17046683715) (lf 1286173) (lf 1286173)) (node (lf 1007679) (lf 7379481350381815316524) (lf 1007679) (lf 1007679)) (node (lf 17181712606) (lf 1130494776001740822) (lf 17181712606) (lf 17181712606)) (node (lf 3260711) (lf 127554489745446) (lf 3260711) (lf 3260711)))) (node (node (node (lf 10134610055) (lf 3457393) (lf 8560262135479863541828) (lf 10134610055)) (node (lf 7046766629) (lf 123155503644696) (lf 7046766629) (lf 7046766629)) (node (lf 13490495621) (lf 8855337974269622157364) (lf 13490495621) (lf 13490495621)) (node (lf 132506789404873) (lf 1130511270958104632) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 10671480967) (lf 89620667662364) (lf 10671480967) (lf 10671480967)) (node (lf 1071961176664260774) (lf 131951865233436) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16040648847) (lf 123159664394326) (lf 16040648847) (lf 16040648847)) (node (lf 140753663541484) (lf 1130537662727225452) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 118207768879239) (lf 13087703092) (lf 118207768879239) (lf 118207768879239)) (node (lf 93696104730989123407855654) (lf 7379472340983537303592) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14564384921) (lf 1130537656284774412) (lf 14564384921) (lf 14564384921)) (node (lf 3260675) (lf 9932767252) (lf 3260675) (lf 3260675))) (node (node (lf 86441664369572064459407374) (lf 6715326495137909162008) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 2056347) (lf 7896071249239915102252) (lf 2056347) (lf 2056347)) (node (lf 1925351) (lf 11006861348) (lf 1925351) (lf 1925351)) (node (lf 3391803) (lf 135253084520516) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1204363) (lf 3342663) (lf 17181802604) (lf 1204363)) (node (lf 88255274414891845003001860) (lf 8264916047727113371672) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4362592311) (lf 139649520484396) (lf 4362592311) (lf 4362592311)) (node (lf 6778560549) (lf 16846258284) (lf 6778560549) (lf 6778560549))) (node (node (lf 92919001325701) (lf 3359103) (lf 1153056760107286632) (lf 92919001325701)) (node (lf 1044928033423917192) (lf 7895963154052764991516) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 44535120453701) (lf 105565330604086) (lf 44535120453701) (lf 44535120453701)) (node (lf 68727060930605) (lf 1071964473856475204) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 82814444134824463330082835) (lf 1144003926154002462) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1466419) (lf 8855211861385427648542) (lf 1466419) (lf 1466419)) (node (lf 16443400341) (lf 1130485978969063432) (lf 16443400341) (lf 16443400341)) (node (lf 113039213249465437307715638) (lf 134149546344456) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 48929945346057) (lf 12885450816) (lf 48929945346057) (lf 48929945346057)) (node (lf 31339772813337) (lf 7379517376979811090472) (lf 31339772813337) (lf 31339772813337)) (node (lf 1826911) (lf 1130531059349127182) (lf 1826911) (lf 1826911)) (node (lf 3244303) (lf 9002749780780306956310) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4630814725) (lf 3359067) (lf 7305793448880598712356) (lf 4630814725)) (node (lf 88859811120685952419553314) (lf 8264952076524132401176) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 17114325175) (lf 109962840309806) (lf 17114325175) (lf 17114325175)) (node (lf 7986864231) (lf 1130522264732368932) (lf 7986864231) (lf 7986864231))) (node (node (lf 1206988891270258698) (lf 878301993096364056) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 3020201997) (lf 7895990175650529263644) (lf 3020201997) (lf 3020201997)) (node (lf 57730333810761) (lf 7896107289032050409536) (lf 57730333810761) (lf 57730333810761)) (node (lf 16175194347) (lf 1130537660177088582) (lf 16175194347) (lf 16175194347))) (node (node (lf 86321931657349) (lf 783720896249823267) (lf 86321931657349) (lf 86321931657349)) (node (lf 64325255864341) (lf 8264961087021922041886) (lf 64325255864341) (lf 64325255864341)) (node (lf 65426781003799) (lf 1130534357481406472) (lf 65426781003799) (lf 65426781003799)) (node (lf 2056427) (lf 1153056753664835592) (lf 2056427) (lf 2056427))) (node (node (lf 972861642219094152) (lf 117656066375747) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 101716973658265) (lf 9371909852132142661672) (lf 101716973658265) (lf 101716973658265)) (node (lf 17114587295) (lf 137998642053140) (lf 17114587295) (lf 17114587295)) (node (lf 3440927) (lf 11006509092) (lf 3440927) (lf 3440927)))) (node (node (node (lf 2617319431) (lf 3178857) (lf 972878680488017976) (lf 2617319431)) (node (lf 2751782949) (lf 9371810764144247308312) (lf 2751782949) (lf 2751782949)) (node (lf 581699) (lf 7896026217641687826484) (lf 581699) (lf 581699)) (node (lf 15503777959) (lf 1130522264866586662) (lf 15503777959) (lf 15503777959))) (node (node (lf 10537246853) (lf 711654507528044572) (lf 10537246853) (lf 10537246853)) (node (lf 4228243495) (lf 8855301932278463594524) (lf 4228243495) (lf 4228243495)) (node (lf 972888033719779464) (lf 12885917760) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 7584211049) (lf 1130531064315183192) (lf 7584211049) (lf 7584211049))) (node (node (lf 30238650327059) (lf 810743601377476654) (lf 30238650327059) (lf 30238650327059)) (node (lf 9002839869819446395028) (lf 8855446048566051340318) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9076798002144061472918) (lf 891797947766325260) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 141303419248833) (lf 7305649321597894688782) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 10478164998020038606868) (lf 139651063988348) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1548459) (lf 783720901484331052) (lf 1548459) (lf 1548459)) (node (lf 942181) (lf 891797948437413910) (lf 942181) (lf 942181)) (node (lf 3211569) (lf 17181229094) (lf 3211569) (lf 3211569)))) (node (node (node (lf 13355901063) (lf 3277173) (lf 972886377069412422) (lf 13355901063)) (node (lf 3825541129) (lf 1080947481775046680) (lf 3825541129) (lf 3825541129)) (node (lf 1630279) (lf 8265105214304626065460) (lf 1630279) (lf 1630279)) (node (lf 128108474212521) (lf 1044936279022436408) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 1302671) (lf 1144021518205829148) (lf 1302671) (lf 1302671)) (node (lf 8781505959233624260750) (lf 139648446742556) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 15973728398) (lf 1080981566635507798) (lf 15973728398) (lf 15973728398)) (node (lf 16577896691) (lf 1130538762373087342) (lf 16577896691) (lf 16577896691))) (node (node (lf 118209782145171) (lf 1144013272338382900) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015777091751) (lf 774711503206318120) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101272265) (lf 698140415144149006) (lf 15101272265) (lf 15101272265)) (node (lf 3416479) (lf 135249863294996) (lf 3416479) (lf 3416479))) (node (node (lf 999903581552459918) (lf 86871619387416) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4362575917) (lf 9371810775139363586092) (lf 4362575917) (lf 4362575917)) (node (lf 1990891) (lf 12349300792) (lf 1990891) (lf 1990891)) (node (lf 3375425) (lf 127556637229126) (lf 3375425) (lf 3375425)))))) (node (node (node (node (node (lf 155655) (lf 3178821) (lf 15570108496) (lf 155655)) (node (lf 352291) (lf 7379454317788934766616) (lf 352291) (lf 352291)) (node (lf 8389107765) (lf 9371846803936382615596) (lf 8389107765) (lf 8389107765)) (node (lf 8929278100447367282850) (lf 13288128539) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 9740205143286557491204) (lf 3309943) (lf 1062968266563715152) (lf 9740205143286557491204)) (node (lf 92919941079177) (lf 6198817663272125448220) (lf 92919941079177) (lf 92919941079177)) (node (lf 12027736550504384708614) (lf 123157382692916) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1049465172316979368) (lf 1130537659237564472) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 11745222791) (lf 900809546275553310) (lf 11745222791) (lf 11745222791)) (node (lf 7583686697) (lf 7379454321087469649950) (lf 7583686697) (lf 7583686697)) (node (lf 1513271053890756680) (lf 131956428636256) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 1675407238955417652) (lf 6124994647185017716744) (lf 1675407238955417652) (lf 1675407238955417652))) (node (node (lf 6715326495144419672198) (lf 1008906383028650038) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 100617327796375) (lf 8264925063722461151272) (lf 100617327796375) (lf 100617327796375)) (node (lf 761939) (lf 747682759824424974) (lf 761939) (lf 761939)) (node (lf 3178761) (lf 108861718052886) (lf 3178761) (lf 3178761)))) (node (node (node (lf 7158066364012550996100) (lf 3178833) (lf 17181884534) (lf 7158066364012550996100)) (node (lf 99517413499013) (lf 6715398552731947221016) (lf 99517413499013) (lf 99517413499013)) (node (lf 4228309023) (lf 7379517380278345973806) (lf 4228309023) (lf 4228309023)) (node (lf 16443613413) (lf 16510050422) (lf 16443613413) (lf 16443613413))) (node (node (lf 110512261243017) (lf 3539327) (lf 110512261243017) (lf 110512261243017)) (node (lf 3154485291) (lf 9371702679952213475356) (lf 3154485291) (lf 3154485291)) (node (lf 57729796874311) (lf 109963377180726) (lf 57729796874311) (lf 57729796874311)) (node (lf 15906726061) (lf 1130538759554515012) (lf 15906726061) (lf 15906726061))) (node (node (lf 29139004465171) (lf 810740295393411107) (lf 29139004465171) (lf 29139004465171)) (node (lf 12282405043) (lf 8855220868584682405918) (lf 12282405043) (lf 12282405043)) (node (lf 134154915823812) (lf 747682759421771784) (lf 134154915823812) (lf 134154915823812)) (node (lf 140204310192311) (lf 1153012773199069192) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 48932092846089) (lf 963880284506996808) (lf 48932092846089) (lf 48932092846089)) (node (lf 31339638497305) (lf 8265006128515753967656) (lf 31339638497305) (lf 31339638497305)) (node (lf 6376054815) (lf 1130538755930636302) (lf 6376054815) (lf 6376054815)) (node (lf 3162391) (lf 8560172038198548529174) (lf 3162391) (lf 3162391)))) (node (node (node (lf 13221568645) (lf 3375457) (lf 8560262117887677497380) (lf 13221568645)) (node (lf 96218610196615) (lf 8264961083723387158552) (lf 96218610196615) (lf 96218610196615)) (node (lf 4362575929) (lf 963865986091106350) (lf 4362575929) (lf 4362575929)) (node (lf 6912794663) (lf 1130534359360454692) (lf 6912794663) (lf 6912794663))) (node (node (lf 1155211) (lf 963877532842246168) (lf 1155211) (lf 1155211)) (node (lf 103915460010125) (lf 7379508363183486566428) (lf 103915460010125) (lf 103915460010125)) (node (lf 119310502125765) (lf 8855401031261475225664) (lf 119310502125765) (lf 119310502125765)) (node (lf 140203773485231) (lf 118757658394704) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 12147957909) (lf 819749693805658147) (lf 12147957909) (lf 12147957909)) (node (lf 134702322573477) (lf 8855301933377975222302) (lf 134702322573477) (lf 134702322573477)) (node (lf 122610110881991) (lf 1130484879725854732) (lf 122610110881991) (lf 122610110881991)) (node (lf 14093884496544365527102) (lf 6051198666989325418510) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 237595) (lf 16107462768) (lf 237595) (lf 237595)) (node (lf 864792845495894168) (lf 131952670539816) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1585320401457348696) (lf 1130534358286712852) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3227941) (lf 134151425392676) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2617434119) (lf 3342697) (lf 1153056756886061112) (lf 2617434119)) (node (lf 2751782921) (lf 9371846792941266337816) (lf 2751782921) (lf 2751782921)) (node (lf 1728707) (lf 7379562419573154644020) (lf 1728707) (lf 1728707)) (node (lf 62129453998121) (lf 1130534359494672422) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 25840603750407) (lf 878307490923020316) (lf 25840603750407) (lf 25840603750407)) (node (lf 61026049777679) (lf 9371846795140289593372) (lf 61026049777679) (lf 61026049777679)) (node (lf 15906414733) (lf 9371909869724328706120) (lf 15906414733) (lf 15906414733)) (node (lf 7584161873) (lf 1130538760896692312) (lf 7584161873) (lf 7584161873))) (node (node (lf 87421443301523) (lf 1080959579020197934) (lf 87421443301523) (lf 87421443301523)) (node (lf 34638441930791) (lf 1080950780309930014) (lf 34638441930791) (lf 34638441930791)) (node (lf 48934106505241) (lf 1130522263121756172) (lf 48934106505241) (lf 48934106505241)) (node (lf 1157564758318907584) (lf 9076536752677232869390) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 103364630364300) (lf 7379400274593406222360) (lf 103364630364300) (lf 103364630364300)) (node (lf 1564827) (lf 98967589650476) (lf 1564827) (lf 1564827)) (node (lf 942147) (lf 1130531059885998102) (lf 942147) (lf 942147)) (node (lf 3359031) (lf 129754720993336) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1106053) (lf 3293509) (lf 127557845188696) (lf 1106053)) (node (lf 1400995) (lf 756688308603781144) (lf 1400995) (lf 1400995)) (node (lf 12953559221) (lf 9371909854331165917228) (lf 12953559221) (lf 12953559221)) (node (lf 7047258181) (lf 2056272) (lf 7047258181) (lf 7047258181))) (node (node (lf 9740205152083657170948) (lf 3219847) (lf 140751984590928) (lf 9740205152083657170948)) (node (lf 128104447402121) (lf 7084261378811794538524) (lf 128104447402121) (lf 128104447402121)) (node (lf 127008023060679) (lf 1080962874937835572) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449960523) (lf 107762542051396) (lf 7449960523) (lf 7449960523))) (node (node (lf 9530605704) (lf 1080971123556745246) (lf 9530605704) (lf 9530605704)) (node (lf 7583834157) (lf 756691607138664478) (lf 7583834157) (lf 7583834157)) (node (lf 16309215443) (lf 1144037459111149664) (lf 16309215443) (lf 16309215443)) (node (lf 16443547829) (lf 91268592222216) (lf 16443547829) (lf 16443547829))) (node (node (lf 7896026205551489900678) (lf 12214362166) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 9076653869361651925142) (lf 7084360464600666636328) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1826971) (lf 1130511268139532302) (lf 1826971) (lf 1826971)) (node (lf 3326217) (lf 17181098006) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2483101701) (lf 3424599) (lf 7969741127546529169444) (lf 2483101701)) (node (lf 8412490009117514285188) (lf 8855220865286147522584) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8523341855) (lf 7896071250339426730030) (lf 8523341855) (lf 8523341855)) (node (lf 16443547813) (lf 2097307) (lf 16443547813) (lf 16443547813))) (node (node (lf 5033287691) (lf 711652308504789016) (lf 5033287691) (lf 5033287691)) (node (lf 11611234443) (lf 7895981168451274506268) (lf 11611234443) (lf 11611234443)) (node (lf 57729259986953) (lf 963870384137617462) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906676909) (lf 972886381565771846) (lf 15906676909) (lf 15906676909))) (node (node (lf 10182836929063844724740) (lf 1008898681950502947) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 16308953267) (lf 7379508364282998194206) (lf 16308953267) (lf 16308953267)) (node (lf 134154915709076) (lf 1130511267736879112) (lf 134154915709076) (lf 134154915709076)) (node (lf 1112522164304265398) (lf 8560172030501967134728) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 101715094462601) (lf 13423370312) (lf 101715094462601) (lf 101715094462601)) (node (lf 101717107974313) (lf 8855337967672552390696) (lf 101717107974313) (lf 101717107974313)) (node (lf 17114603743) (lf 1130493676355878932) (lf 17114603743) (lf 17114603743)) (node (lf 3522841) (lf 8707908120375079010326) (lf 3522841) (lf 3522841)))) (node (node (node (lf 11074183301) (lf 3490145) (lf 1153022670817132582) (lf 11074183301)) (node (lf 127005875364007) (lf 9371765728147973521432) (lf 127005875364007) (lf 127005875364007)) (node (lf 106115624304824) (lf 9371954891426951331886) (lf 106115624304824) (lf 106115624304824)) (node (lf 15638257863) (lf 882796796832153638) (lf 15638257863) (lf 15638257863))) (node (node (lf 10537246853) (lf 10201096216) (lf 10537246853) (lf 10537246853)) (node (lf 1062952877763674276) (lf 810733703155580956) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 119310502125705) (lf 8855446067257749012544) (lf 119310502125705) (lf 119310502125705)) (node (lf 17114718383) (lf 138004547862608) (lf 17114718383) (lf 17114718383))) (node (node (lf 12147925125) (lf 900814494413422636) (lf 12147925125) (lf 12147925125)) (node (lf 134702591025301) (lf 7896107270340352737310) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804250415255) (lf 1130493675819008012) (lf 135804250415255) (lf 135804250415255)) (node (lf 9445881521099734106302) (lf 101164599672846) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1302683) (lf 1015875) (lf 1302683) (lf 1302683)) (node (lf 1007677) (lf 139649252048936) (lf 1007677) (lf 1007677)) (node (lf 141302345490649) (lf 10403102742) (lf 141302345490649) (lf 141302345490649)) (node (lf 3162407) (lf 107763280150566) (lf 3162407) (lf 3162407)))) (node (node (node (lf 10134560903) (lf 3285391) (lf 972885277557784644) (lf 10134560903)) (node (lf 57727112241161) (lf 963853891463200792) (lf 57727112241161) (lf 57727112241161)) (node (lf 11953940559313576148996) (lf 864790092823658548) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 13282128667113555558440) (lf 1130538757541249062) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 10671480971) (lf 10940022812) (lf 10671480971) (lf 10671480971)) (node (lf 131404458746023) (lf 9371909845535072895004) (lf 131404458746023) (lf 131404458746023)) (node (lf 1933452) (lf 139651399532616) (lf 1933452) (lf 1933452)) (node (lf 141303419363561) (lf 1099005862830047336) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 100615985504407) (lf 864790095440904244) (lf 100615985504407) (lf 100615985504407)) (node (lf 65424633258007) (lf 1144001175227432990) (lf 65424633258007) (lf 65424633258007)) (node (lf 1549291054346862616) (lf 1071941932861472780) (lf 1549291054346862616) (lf 1549291054346862616)) (node (lf 3195139) (lf 90169885884436) (lf 3195139) (lf 3195139))) (node (node (lf 10551960965571011592206) (lf 702645113075236888) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 2056371) (lf 8855256905078282829868) (lf 2056371) (lf 2056371)) (node (lf 1990885) (lf 1130538756467507222) (lf 1990885) (lf 1990885)) (node (lf 3211577) (lf 13153992772) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 1204359) (lf 3227975) (lf 17181769832) (lf 1204359)) (node (lf 88253503491431971867082756) (lf 7084324427007554584600) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12685058205) (lf 1080958476891324460) (lf 12685058205) (lf 12685058205)) (node (lf 7315693605) (lf 15570526312) (lf 7315693605) (lf 7315693605))) (node (node (lf 10268778629) (lf 3473789) (lf 1071986461069115472) (lf 10268778629)) (node (lf 128105521160329) (lf 711654511353249820) (lf 128105521160329) (lf 128105521160329)) (node (lf 15503777927) (lf 1144013269855338548) (lf 15503777927) (lf 15503777927)) (node (lf 1941613) (lf 1044942876092203076) (lf 1941613) (lf 1941613))) (node (node (lf 1147016) (lf 89620801880094) (lf 1147016) (lf 1147016)) (node (lf 1369155862459154472) (lf 7084324430306089467934) (lf 1369155862459154472) (lf 1369155862459154472)) (node (lf 14564352149) (lf 1130480481410842632) (lf 14564352149) (lf 14564352149)) (node (lf 69826975162455) (lf 9127460872) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 31337759301653) (lf 1144014371850010678) (lf 31337759301653) (lf 31337759301653)) (node (lf 1515577) (lf 98967321215016) (lf 1515577) (lf 1515577)) (node (lf 8389402717) (lf 972862741193359374) (lf 8389402717) (lf 8389402717)) (node (lf 3326221) (lf 7305649325995941199894) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4630618117) (lf 3211609) (lf 7969822192339821985828) (lf 4630618117)) (node (lf 30239724216359) (lf 7084360455804573614104) (lf 30239724216359) (lf 30239724216359)) (node (lf 17114341567) (lf 9371810776238875213870) (lf 17114341567) (lf 17114341567)) (node (lf 7986815079) (lf 1130504672546062372) (lf 7986815079) (lf 7986815079))) (node (node (lf 24740957888517) (lf 810737553325326360) (lf 24740957888517) (lf 24740957888517)) (node (lf 1417261) (lf 9371720694350722990108) (lf 1417261) (lf 1417261)) (node (lf 57730333745221) (lf 131953610063926) (lf 57730333745221) (lf 57730333745221)) (node (lf 69826438324271) (lf 1130533262130511942) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 99516339626131) (lf 13087604776) (lf 99516339626131) (lf 99516339626131)) (node (lf 64324987412501) (lf 810734802667208734) (lf 64324987412501) (lf 64324987412501)) (node (lf 65426915254343) (lf 1130522262853320712) (lf 65426915254343) (lf 65426915254343)) (node (lf 1040507) (lf 1044909887320621064) (lf 1040507) (lf 1040507))) (node (node (lf 119307280490633) (lf 14362632278) (lf 119307280490633) (lf 119307280490633)) (node (lf 101717107875993) (lf 8265105207707556298792) (lf 101717107875993) (lf 101717107875993)) (node (lf 14967038111) (lf 882790749048438804) (lf 14967038111) (lf 14967038111)) (node (lf 3522845) (lf 101166076067876) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1105927) (lf 3260771) (lf 8707908129171172032550) (lf 1105927)) (node (lf 8486322021408760414342) (lf 8855301930079440338968) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 140750441922744) (lf 139649654702126) (lf 140750441922744) (lf 140750441922744)) (node (lf 16040911015) (lf 91269867634726) (lf 16040911015) (lf 16040911015))) (node (node (lf 1286285) (lf 107212585271320) (lf 1286285) (lf 1286285)) (node (lf 1062952877763625100) (lf 100066027552796) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 128106595131529) (lf 131954281152576) (lf 128106595131529) (lf 128106595131529)) (node (lf 62129856946257) (lf 138005219033168) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 30238650343447) (lf 11544059948) (lf 30238650343447) (lf 30238650343447)) (node (lf 6936804533563976614036) (lf 117658348077086) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 8191327264458147414166) (lf 1130504670935449612) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 141304358904033) (lf 6125057700878335901710) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 33537050976269) (lf 17047249022) (lf 33537050976269) (lf 33537050976269)) (node (lf 94905178124558540946620442) (lf 8264925065921484406828) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 17181712600) (lf 1130504671606538262) (lf 17181712600) (lf 17181712600)) (node (lf 3309863) (lf 129753513033766) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11208351879) (lf 3482023) (lf 8707836088069808390212) (lf 11208351879)) (node (lf 31338833158153) (lf 1008889887736987672) (lf 31338833158153) (lf 31338833158153)) (node (lf 13490495621) (lf 109963242962996) (lf 13490495621) (lf 13490495621)) (node (lf 132506789404841) (lf 1130512370469748792) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 11745222791) (lf 85770229014556) (lf 11745222791) (lf 11745222791)) (node (lf 1071952929991475342) (lf 1080949680798302236) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 15973728454) (lf 1008923972597448790) (lf 15973728454) (lf 15973728454)) (node (lf 140753663541480) (lf 1099009161364930670) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 118209782161559) (lf 98966986260532) (lf 118209782161559) (lf 118209782161559)) (node (lf 93696104730989123407855638) (lf 8264916056523206393896) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123709622509769) (lf 1107970729880502284) (lf 123709622509769) (lf 123709622509769)) (node (lf 3326211) (lf 127553281785876) (lf 3326211) (lf 3326211))) (node (node (lf 855771350710796430) (lf 7379409281792660979736) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 9224227824150015983770) (lf 8265006130714777223212) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1990887) (lf 16845668388) (lf 1990887) (lf 1990887)) (node (lf 3506491) (lf 17181474884) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1335435) (lf 3457353) (lf 135255903092846) (lf 1335435)) (node (lf 99517413531813) (lf 8855211858086892765208) (lf 99517413531813) (lf 99517413531813)) (node (lf 4362592303) (lf 1144008871808827436) (lf 4362592303) (lf 4362592303)) (node (lf 15906709733) (lf 15973179502) (lf 15906709733) (lf 15906709733))) (node (node (lf 110511187370117) (lf 3383707) (lf 1153056760509939822) (lf 110511187370117)) (node (lf 8560118005452542083208) (lf 8264898035527627112476) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 48933166964805) (lf 864791192335286326) (lf 48933166964805) (lf 48933166964805)) (node (lf 68726792429613) (lf 1130534361507938372) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 10134659219) (lf 774711497837576227) (lf 10134659219) (lf 10134659219)) (node (lf 3691421747) (lf 94568603549726) (lf 3691421747) (lf 3691421747)) (node (lf 16443449541) (lf 10402988040) (lf 16443449541) (lf 16443449541)) (node (lf 140204310421719) (lf 135249057988616) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 48932092846103) (lf 13087801408) (lf 48932092846103) (lf 48932092846103)) (node (lf 35737953558569) (lf 7896026211044618059816) (lf 35737953558569) (lf 35737953558569)) (node (lf 6510338135) (lf 1130533258372415502) (lf 6510338135) (lf 6510338135)) (node (lf 3326223) (lf 9076536757075279380502) (lf 3326223) (lf 3326223)))) (node (node (node (lf 78582687194285503361908741) (lf 3391835) (lf 7969876235535350530084) (lf 78582687194285503361908741)) (node (lf 88859811084653856798556166) (lf 8855247886883911794712) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12819226783) (lf 9371846805035894243374) (lf 12819226783) (lf 12819226783)) (node (lf 7449927751) (lf 1044925283906158628) (lf 7449927751) (lf 7449927751))) (node (node (lf 9887652997285959254020) (lf 864780748853870616) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 7315234853) (lf 8855220867485170778140) (lf 7315234853) (lf 7315234853)) (node (lf 48933703852041) (lf 109964048269376) (lf 48933703852041) (lf 48933703852041)) (node (lf 16175194343) (lf 1107994370387132486) (lf 16175194343) (lf 16175194343))) (node (node (lf 99516339658901) (lf 783720904101576748) (lf 99516339658901) (lf 99516339658901)) (node (lf 64324987297813) (lf 8855256897381701435422) (lf 64324987297813) (lf 64324987297813)) (node (lf 65426780905495) (lf 1130537656016338952) (lf 65426780905495) (lf 65426780905495)) (node (lf 14020088513050675216444) (lf 6051207673089068548108) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 972878684850667668) (lf 15033720928) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 106115288604825) (lf 8855446054063609479208) (lf 106115288604825) (lf 106115288604825)) (node (lf 1843297) (lf 1044920335634071572) (lf 1843297) (lf 1843297)) (node (lf 3490079) (lf 118758262374436) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4764803079) (lf 3211625) (lf 140749837041720) (lf 4764803079)) (node (lf 31338833174565) (lf 7896107267041817853976) (lf 31338833174565) (lf 31338833174565)) (node (lf 614467) (lf 8264961099116549947444) (lf 614467) (lf 614467)) (node (lf 9076870068535266164902) (lf 1044926383417786406) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 11610988677) (lf 878288799225069596) (lf 11610988677) (lf 11610988677)) (node (lf 3154436111) (lf 105563585773596) (lf 3154436111) (lf 3154436111)) (node (lf 1044945627757707400) (lf 139650862661696) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7584211025) (lf 1130533263338471512) (lf 7584211025) (lf 7584211025))) (node (node (lf 47830836371475) (lf 819750800632234030) (lf 47830836371475) (lf 47830836371475)) (node (lf 9002857884217955877012) (lf 123155906297886) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076798001593970114710) (lf 1130512367516958732) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141304291786976) (lf 7969732108252646506510) (lf 141304291786976) (lf 141304291786976))) (node (node (lf 10478164998020038606860) (lf 5829873772398985314328) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1548443) (lf 7084360466799689891884) (lf 1548443) (lf 1548443)) (node (lf 827459) (lf 1130512368188047382) (lf 827459) (lf 827459)) (node (lf 3244337) (lf 107764488110136) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13356032135) (lf 3342709) (lf 140750776565830) (lf 13356032135)) (node (lf 7046897705) (lf 9372026936926361485336) (lf 7046897705) (lf 7046897705)) (node (lf 12027736550504451858498) (lf 8855401024664405458996) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 132506789159081) (lf 1130531062167699512) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 1433743) (lf 756694358199435294) (lf 1433743) (lf 1433743)) (node (lf 3154485289) (lf 1144000075715805212) (lf 3154485289) (lf 3154485289)) (node (lf 130856783495310) (lf 9372026971011221946454) (lf 130856783495310) (lf 130856783495310)) (node (lf 16577880275) (lf 140754334629998) (lf 16577880275) (lf 16577880275))) (node (node (lf 100615985488007) (lf 864791194952532022) (lf 100615985488007) (lf 100615985488007)) (node (lf 105015777091735) (lf 9371720700947792756776) (lf 105015777091735) (lf 105015777091735)) (node (lf 15101272217) (lf 1130485979371716622) (lf 15101272217) (lf 15101272217)) (node (lf 3449251) (lf 17181081620) (lf 3449251) (lf 3449251))) (node (node (lf 8191210140077751713934) (lf 711652312329994264) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362575901) (lf 7896107278036934131756) (lf 4362575901) (lf 4362575901)) (node (lf 1925315) (lf 16845832248) (lf 1925315) (lf 1925315)) (node (lf 3408193) (lf 130855172161606) (lf 3408193) (lf 3408193)))))))
set_option maxRecDepth 524288 in
private def p32433 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x489e1028647048145063289140a33b08140cd8369233a0232912c2df047d488e3c792218ff620748d2521f88ba190c29b8484a43b110c90dc5bd03f5219e43387d8a4330da419e915523d9485e88288148abb15743ec5215908a1f5a3b6c76d100d484e2fe86d0a42319bc907d16910b94836170823ea417116c30c84708abb1fec40e84828ab7156c2c5855ca41315d4903c5090ab10d8622d8069094214fc901836102c948161b891ec90cf1fec433866a86c30d8440c52038c8614fc2425201a3ae017c432808b0f1b21143c651ff836201bc05443938cb201cc24c439187220f8c1c951fd8c421a1a8acc20322b147b610291eca3f703f40c551f9840a0dac1368241231219c28fbc7d30f3b220c3ce51f58a9a12628f9c011001e061a8f8c00f031147be102826b047e466c04551ed8c76019c12051eb840a04640cb836904821ea60b287d506c321bc3d4435d86c20f6c1ae51e983921cdc2d0842f0e8a42c40f851e78b6612242aa51e58b561742881c07f2205478e0a0852aa3c316b42ea510f8b721b043a650258882443a0c7c18f18de102c5ef418f88020fec1fe8be88317063c00b818a9eff3dfc8128fc104ee3f92812c27b05063eda7bfcf191e2209e47864f1da04a3f2c19f8f7e9e0b3c1478e833f1e19477e105804b0455477652083a918d9476e08f8150a3b315f42e851d78c7219ba8eac6310465474e28d8594a3a31bf438841018202009a8e7c439071547363028026a397047c0c445ed8bd617b436851c98b1a13e28e3c7fb10cd471631490f4a38718ec035866f23831db442e51bf829a0d6a8dec5b30b291cc639c87628e5b1cb42fb873091270f5c4498890a1af073c86b859484b3083432d8258a37716b427b47f987ae20143fc51b986ee46de45187eb91161faa8dac6530e961caa0fec43f03f9079e0e681e6a367142c380487b911e21ea8d8c20f055e009a8c1c05f230546be85683bf02a146b61b58240a35710cc22751a981f204528d3c7870edb1db44098482a34b191c241c45d0905468e22e806b090921f6437887ca3430c9c1fb519f841a195c303519d8482466e4018786a333135c34051978b5a13e28cac28b0cae01c412a519381121f163e29191911e1e228c7c8610fbf220c3ef518d8cda462e11f9189900621728c3c88d0fb546168b48826a30711742419181811245fe409888d0f0d45f626084a71a6145ee15682f2a2f33a1c19c8dc8a2ef01b427c46ff8c0e1cec37f8594a2eb16fc3b4517389a61a028b8c64b0d0545be00687c3111a1daa449c89f0fe51df6449877d1092171a8b6c3ff089145ae22d846e88ff117423f5169911a204a8b3d1671faa09747e0516784ea09a47da421b8406086a8b2c06d22c701cc27c51618c961a028afc45b0c1e12cc237515d8f2a1f1a8adc5ad0ba1456619c8611007208728abc60f096e19ba8aac3ab0f9e22343f651538b7a110c3a950bf887642fa8a8c47309d5453e39c85b50e4e1d428a6c1c9084e055c0f8514b909e214440041fb839e07ea3b8c77f0f79116610580450c5e0d34148823088af11641ec84568edf1e2400687710edd45262e48747228f227442347ad91161eb28a2c4410ea9450e31282890d0945061068381051a095a89fc6dd0c6a19c289ec611043544ee2a58498a27314642ca51378c421a0a89ac32f07ed44ce193838ca263449c3f7512f911a2172896c11f03191d5639c87548fe321bc3f8512b88c6082c0298026a1f314242ca4007800e000487c47a3911e1e8a435c88d10d544a6893885e901f211440750f9825e43e42b65127911e1f1288cc6fd0e5d1f3619983c28ef31de43e640b383a602ca41cc86f10711ee688c87b8a24b1acc17c51238e72096432b865b0ea9448632d8256a23f083412c511d823e061a88dc41903c9446644f8846a22f052c09c8026a22b04d40a28026a2270ab417c483190621722888c3bf21d507f62dd81cf021207f2887c7390b721b3c3a9510d841a197412c510b88261152884c5090a59441e405879591061e5287fc1cd21fd1e9643787a4a1f343e43d15105911e2022881c65d04ad44063d98848906342dc424482f90a220c23bfc77f105d43fe20981e6a1fb203c42287caa1f7104487050f9911e20da3a7c7390e9d002600480010c1e11bc33790f79012223c42f50f58d221ac2879c2ad05e91a2e32686808d131a242f5868aa1e31e0c44c50ef816a1a5c87048758ca61caa3c0c78110e9433e20490cea1db227444850eb8822113a874c3bf089d439e1dd90aaa1cb143401342fd872a0fac17e50e3841e08441fb50e1855a0b4a861c7352185437e8638448a1bb1ffc3d9c8950f65436e10f90d9882a0b3286bc12103f51f9644a87e4a1ab119c2ca50d3824a4346381852aa19f166c34e8740a19b0c9c865c2ad082a0fda864c1c70b360772863d0b70ffd431620b813f2149430e2cd873ea183051c0e250bf839e05bc0fd4803911a1f3a3c2c785100542f608f8026a177073c0fe50b98a1214aa85bc895112542d63fe90b3913e1ee2858c8a50f7f21443df489d913e2272857c0b505a542b61dc90ab881e113a854c415059d429e44e889f0ff91ed60e680e10832079a3c1c7830f6907960e6814103c942960e681e4a147071c2cc83ff03b942860e485a3084207c22e6c0a70389172e2e685850b95) (ReplayFast.packedGroup 6 0x193c24c47a783321e9a41dc199107521b6031886c912b18ec8fc488f80ba47ba446c4af2401222e135919c910b18ec8c648838c16492a237c45b08dd21de31d918a90df18ec95747a980d61ea238ec0690e39216e035925c90b30834891485780b24a5242ac05d22a91a8636c86a090a3017491245e180ce1782427c06b247d211622e9202908701ac9334841840644f241fc62322e507760e381dc83db07240f641f3839207ca10cc2030431085e1018216843b080c10e41df838e077a0f0c1c703c1076e0e381da88d7116c235446d88b611b20fac1c903e907c60e481f083df07240f74243840a090a11dc2050475121622e8484847f081411f423d840a08f23a4c7370e911d1639b8744907b1cd4867473f8e6a1cfa243c45d090d1d0639a87408e8f1cdc3a34805896e4ae23e0c8050f811ede40287b68f5f20143d747f590a21fd208ec85102391fee428884e8eef1fec3bb479f8ff61e7a3cbc7fb0f2d1e3e3fd878e8ef721143bd481b908a206a40fc877103d192644586488fc322543f04775912a1dd23fbc89f0fed1f9e44f87e6864b21bc192482b90de22123d0c8830f412096441882a8f27223c3c9476b911a1daa324c85b0c9117a642c85e89047215c2f4482190aa17a22c4c8430b111fde41e85888feb21042c447e1907e1622272c82509c91e8641084e48ef7208c27243d78fee0f5a3bac7f507ad0c963f08324823b1e8408e403f8ef600fa006c77500191dce3b9800c8ed71dac00647778eee00322fec5fd0d6122260328888a3cb15c48f2522780d6489a1c9c4650725475610591d4a32b08348ca51b38e7646ca887c739221d469603591a4a2b309e48ac51438ca2450a091c1d102451c0639d87008e9b1ce43a647518e721d423a9c7390ea50956106825484a7083412941e3839a078a0f4c1cd03d108ce10582328463082c118422d841608b2117c20b045d094610682508d2b1cf434a449988ca1262115c20b045507e60e781f883ff073c0ff41f7839e07da861c40d2185448603d9120a51f16e494752878cb24a1a8a0c07b2281453e21e914ea2a71ce48a9510d80fe4432960c06500d63d5a95fc3eb07ca0e3295ec0270bf20952956c167004d455e25b915685af0a2c88142418c760814956824085a30b441ee82d68bb71ae42ed866aa5771b7433552b9807611c28c6c269231944be07f8112a19b133c232854b07251f3e31c87cf225e475a177c4392199095e1458071041a465432b82eb05de095a946c071051648d23ecc7fb0fb1492e13f928c902709b492547cf840a11743e78813048212141b185310319095e12b92b786f60fda237c03708dd462e1348205227e0b848c548878df614fc1b88886a53f194c94f518d840a0b8436e918ca56b462433652b3808e13548ff455d8c7215721b0c11906c14ac631c91c0a2af00ec8ab90f708e148661369218910f05943d5c71b110e1eaa957c26d011e4ab68c4866ea24308341c49120a557483c33652a9841a0e0c32d8252a54f16ec27b5235841a48d2952c333025d11c622d860f08e14a5e22e9296a233196c1c19118a547183433752a1840a0902925c2050c76492a8d3c639234d4a7e3a58728a53b18e42415103841a440a94dc02d0346022a94cc103004d4a5e29c8484a41b081490651038702440a94ac63b24494a4e30786350dba19b291ac65b2469471e3c791c70cd94a468e3878ea51f1b3c8a2528d8dc619b293fc1b524fd4a2e8cd8084a3eb01f48fa45178a2e1652944c4f30b294a1e232807d0aa612628f5c06723d545262d0914890db0b7c323820508ba4a1c436887311061fec40b87d30f3e121c121816301d94a1e34686d90d7145560d0833d04d60dac8aa808e8f3322343cc5285910621b2350c2c10c2a1a82941d187062d49260d992488f530dc429f87a9244d49f6323806b040a0b8493e5253840a494a940c1b724ff010c054527d8d1a08fc35c87d90ff621ca93dc33d148149e605580ea90ff1f6438487fb10fd49de3ab92758b5e17523f9c89f0fe60f5a91bc64f246d49ce21b875908a949c608c8199007604ba937c41506bd48961028267244949b637e8728a4bb14e492e526b8bb2120a934c78f0ff62074240c45d0901497622e826b0c8e4974933c369244d499621b90ac906b204c44688350ad948860359221244d498e1069102a4c306ac054524780d6491a910d2210fb120ee08c81650ada1eac3fd883aa4bf193488c525da42a121292dc48324b303ac3ce8816a4af18843268682a4ab0fac1795253847e0c648c3d1870f9d4946323806b0ab9493e0518a0ca49b1944147923b89ae48ea3d3c03b023211c40b28807111a1e9a2f0c5e10bb2492e1b48240a493153c1c2818aa48f487c90a808ea447488c045408f840a023a350c68d0d414916298872ca3eb193c23284cd23e9490e2fc92418bf6009a91fc45d06e2480c9139215a42a206a91bc623246d44ee232864d099a44ea444c63f0905221e3fd88888e3b190c22e92030a7e206c38e8845110d2206106825690f31c6c43c888d110148f632784c92477188c3435239800603aa8d6c20500ba023e32291ac811b0234000808ea46f132434052358706095a919c45b006211c2918c1ad225948be3239182a45b03fc08a522b8f661eea8c8c4f5022920268c88808a453081432283710481)) (q (ReplayFast.packedGroup 6 0xa5c7ac81970f523d9c32684fb240220fa1c9d2fb1ec24bbc0398393260218ec023851f1ece3d8c0548f6506e21b6c12d860d10ce47b2173c1b705ce3e443b947f18fe200327c8c07110db0a3c435c0a90082044a3b9c2e700e24b4c7de46bb8ee603aa173c1b7244a41247cc836108fe3ef42c185bf255e127417386bb258240aa35dc1131f7a4bd491d84e70c963f0c4368fc485cf019434486d31f2a3e44311923b0c8e3d7c3258f9f1f3614141738827100645a44358243090e1c6435d52af9f323eea912d049052e3edc7de847f1f32412414b81b706c2044c7c192f50a3e148427384fb24023f1c1ae8f6f1f86065c91250499f7a4b447ccc07326020d840db92f69ebf193434343619f7a4b3c039889f25b506de7a6836103723d7c0db9049014202447cc8fb71f6a099497250499f7601947de8fc10c721b9c81fc483102e40de4128502a05f104c8524f6b886a07da1b0cf4d06c23d7c05080911ed63e6632882551e7e13ea7b5c47f036e3d7c05083611f3206d47b54f999f763e6481b902f04ca4b9a7cccfbb1f3214e45d68fb5207b09947db4f9980ca3e4c9618f909f033e6431c86e70906483c3384361a07a11fc0db8f5f00e2028408992af251a06d41068041032613ec96c8657232a2204362836306f60ed47c18123258a3eec9768f81208e41241b0903ea55f3edc7c18fbb1f7e14e45d6827f1f8140f67a68f5f036e044c23f8fbd01424abc81e518ba3163e42957cfb523164abc823826925cd4abe29c9167175940f691f903ca317018c7cb8f9904d24b1a8b9c43b03ed3d7e0db847f1f7a01cc1c9889f219e4c047af81b923163d2c7ac8f671ec23d5c7b1806722e5462e8c58fb69ebf11fc0db8f5f00e64c04867889f10ef4abc0308fc11f6a21dc7e252af9f323e449748f9a9ebf4be47af4f3f8d8a1a220dbcfbd036e3cfa936c6ef0d0140e6326926c836f40e40db84fb0c96028491d5039836e4bf281ac20d0cae2204013832d02453dae27d92d90c9647f429541b788fe3ef40398393113e433c7b581b725b53dae0c992db0372147c9788f6aa0534abc81c826920513dae1ae83911f263e447b5903518c53cfe79f92f59f7612747dc4f959f2e12747ca4f3f80e6227c97a47738f3a1dca3b6cf3f1f323e5c7ca863900ca00dc3b6915ea5f33d2c1c98f671f3b14ec6724f6b9ed63e4c19e8f9ca5e33f047b78fb71f8e48647da467390ba19c633985d90ce14bb629c8bad197a0c4467152eb9f763efc29c8f82a59701cc44f52c189f649ae325923aa40716f40ff42fd88720bf28aac5bb03f140d61b4836b1f3d40c6935916a88ff4554037847f113e40c40218047240540b6816826520693d6e7ae849d1eb54556037903100224552925d2cb206948fe82182692059480e0d892d90a5111fe818801100de45540379203035e06c423f8fb6a40701bc8188011013a45528c4d0f7260541168c49302a07b410c7ae902d247e18ec8fc880310ba19b4981860b207a139c8225031a40601bc976806f2062227c9018fbd04b60a3c14b90291eb240d403192c7094a40dc0d884f923ef16b42c15031a40601bc7de92eb036247fc97f92f920620a2c7ac9039249640d2818c25b1f7a160c2df90311ec23d747ab86e725e24692818d1f70a0e209c40191692582410c8d29030a58347e481692c1253947e603182df0c7608fa8fbd23f0dce40c432391f723f24882981c60f0cd94c0632a8498a5ff01bc97581b125f24bf69688fbca5f73d842538f5ca5f3126432a92f7a52a160a97acfc109663ee2977cf6109663d6a975d20300de4bac97792eca5e718e4373848325e3461428352ef9f7a410412d8fb705164b92976c0a9035e3eda975c06f1f7a1264867865525b63d347e08fb51f8a4ba60318876a5b73f0425e8fbea3ef018c16f823f23ee03b2966d215244d480e0379203015247fc0d5847f113e13ec96c864b259a1a143778fcaa59b188c294447f9f7e3ef47e084bd259a3eec96d912104fe11fa96dc4bd1f6a09b45d852cd9f8212f4966520380de096c90192db051e227c972435386a6149a973d2c11ebe4b1c81752e59e9a3eec7da92dd80ca4b1a95cd2b923494b6e9018fbd25ba06c496d92e0a5c7183433952e19e9a3f047dd924b80ca18e4373924aa5bb480c03780a125b94b7e37386e5209511fe31c86e70ce221748b4848308fe01947af85371ecd4b767df9155023e3dbc0d28a62a5b701bc966c499250e433c32a8f4d23173f047da8fc923163f12901c06f259a06c490192d5823e4552901c06f25aa4b340d89202a5b3162c27c52d788720e32901c89f09f6192c90091550242480a96acfbd00de0e5c14d92d3a19e4b467e084a71f754b361cb806f1f7a4b3444f92cf9f7e12947dd52cd8536433c82052cb84fe410a964c0c3004d4b1e8d2864705be4ae2891c5b1217541068919041094e411a962c463018e009a961d1a50c8e0b7c13292b9903a1f6411f52af84fe099481852958b5a13f2933c65704a9497692e9041093a40fa92ec4b1094a40f2925c483102e209428385bf0b0548fe3739042a44b1b9419e8a3ea4071a0441f86210a59480637791e10b0547e60f591ef86c6062a8cec5bb088642ea8c6c7a50019462e03191738db622528aac189031a44f621d85bb2175448e25e84a52085433e32e8498913f) (ReplayFast.packedGroup 6 0x19049065311857a02ea987c2930c4a4c361a58230a6130cec984530b8c421a02984c61b04394c1e30e916aa60b18fc0159182a5ff0c9c1c75131a2620eaa821d043025d4bf63d287d4a5f7188c2698686a5f3466c11f52f78c9e133434352f58ca21a1a978c07b23dd0d2632e8254858f0d2416352ef80e202a2976c6e7094e19b2975c76b25d31e4405d52e7806a0af410d52e580764b8619c821ca5b71364022829523fd4b562988486a5a7019c1b492a0a5a318bc11852cf864e10e41c7518f862e463c33852c7882a4382962c62509a24b0e3278686a58305ac09152af80de06bc05452ab852a011403891eea52f18941175271a24e217c336526d90ca19c28dec5092379499e2c585d0a4bf00f430e916b0672493e40887790439492e0358647241948fe23f87c2a42f09d425b9216858f0b1c11552258c9649b290bc61d2423086c900d0fd22d547be32886252317220412a823105de08ba8c4c63104614616208844f07ca0b4a883c631045d43de7b1853910694126022822aa08f16cc27e50458b7607ea821c7a50f912e7e1cb839106d22e7a81fc417214940f601e8611206319b4816c85f205744148b54fc7807a45aa436c63b10d93d9e1c0910d1ece498a7dcc63b04de08fa7cfc64700d60b8495c4f9b807611b27ccc6ad0de53e5e31c84a7207d3e561788f918cae447a7c1c11f0202472a7c0c2f124cd3d9e122810903153d968c4883e9ec701a494b4f4d876a113a076c0ed1e993d8621884509ebb00dc4144f5b8b8e1f8442448298a0620a4413910522d240c27acc06511120b8c92c4f57864e0d5a3cec65b04a919ce15a86068cd30be41f582b3004e048c321c58b09f9141e87b8670836f048c01340ed8a0e01947de80ed036e19cc3ce928d09363efc7e484d909aa190c7e08fb90906183c8b4885d0dce19a2503c58f09f1206690b88888f3b19cc2838065036e126c7db8fbf09b213547e08fb904fe0e4a339c50708fa03b403881b7093615843398a071eae11a426d865104aa220416c836310324a343ce8fc8903306dc076850708fa19cc50385611eae11a426d8fb700e21944440836304aa0b642b0847d09361e747e4912125d63e0c0cf80a314d91e760328643243e14dc40a8817103244143ce882b01d61c6c00185dd22d53d5e33981b71f72135c7e04a07851e3f02339c50700ca3ef40db849b0c72120c8b4885d0ce603b49468fbd036e126c31c8b0708fa281c7e18fc91f9614dc67d86ed09f5281e3738fbc8fb311f427d467380ca18e4241916910ba1b9c338827f1f6d141e28387d91f75141e28386731f75141e7dd8fbd0dce03b40db849b0996281c7ab8507104a2184338827f1f72183c33486371f6e4a347e44f57899619740388f5704aa1b9c7dc8f590d8a37d27acc60f05b2126c7e286350cd2217c42e91050f3220147b792d51f060184075800322d53d5e24d825b0dce07ae0f58670940f028c0db47d9836e133c7df4673836e13447e04243a1ee19a20f5d03710c104b621b845481db3d347da8a07025a06dc24d867309ae3ee403291a5103a1f6432382df04860d8c40b879d01da03ac0018815220a482c7c183711ead03b60f580ec9e9718540568037058202ec883916a9beb29ec2b28cfa940f3ed40db8df50ce706dc24d8fbd22ce19ca0f5c1eb23de090a339c6731f811706325861f0dd61a0a096cfb5025a06dc24d91a5103220e42e081b9035e06d47df849b1f0614e47a58f6e8b8306dc24d812d08fa40f4972412d836e126c7de8fb5025a136426781b924963d62096c1b7140e3d6c6fa81b709363ef47ae812d247e3d62096c12d0b813d7682382690ce53d6e0c98f5b09a240b49274f5ba052064c9274f598ce6410a7abcfc924be3f1a7a5c1990ad93d1e30f86829beb13447dd4df18f66428a651c3dd03cd2c1e30586e10cd1204e03388128adf0d3c293412d836e06bc0da8fc100c608140c9845b09363ef42b780b51f0637d46f88f6f0076201408c8807101a1dac3d28839015e04b22b7c49b1f063d042b78f6e8b8306dc2658fb88adf00ec0568b06825b49c4096856f0ada10142cc81df0b8214d459dc7f70f612c1e22d81190ed6201c2364a07814a06da436d1f90dce4112339d1f90dce200c339486789061b6c955476d90ba11fe8b491a4872718e4241860f24210b9e307866e836f3d341c98071036e21b41c98071036e21ac7de847f036e0b9c1c9876d00e2433c14588671f7521de09d812290cf3ef443392e11f6e067c7df486794be14e49708fbe907f00dc8af476d80e2433c41f80a9008e01043b6483f80e2433c7cb806504b63e021c9cf4d1f6a0e4c0db847f05ce3e0c8d2881d0fb2191c032883f22aa219c1b18876907f297c41f816310ef0b7c121439387264b2c7dd486790ce2d3c0ab8ca290cf056c0ac8b3a8ee74a8490a848487273d3423f82e70726462c0db886722ce1dca433c39305ce096c972483fa2aa27da3b9c77322e61ea65038bad02b22c1a3b9ca07175a056c5ce439388fe0b9c039930110ed0d8616f823e85cf06dc7de82e706c23d5c03890cf1eb64bec023828f01510d8623f82e71e960d840db8fbd00ce0e4c9658f5d1eb6191c31187731ebe160c3448f670b7e1b4c29f8487230a14123b9c47f05ce3d2c7de81b706c20e4c9658f5b0a423d1c08c8f5d04b6))) (q (q (ReplayFast.packedGroup 6 0x3b6c28f8521057a3bbc6df835f067e25128ccc4ef022e187ca1e86eb233213aa6a6c47d0b1e35446a684eb290635a426b916109ed520e12e84a729031db49a0547f88c613aa491c1d103a624844918026a8fb11f4a29547b84ce48baa3cc793017551de07f8110a8eb187c34886eb0d61458630f86eb22c151ce12d858f28e3170427b546f8ca21a0aa10c6df0a0543f625a90fd28413b1ea378e93096a3b1aa37c4b9097e3a3aa36c6df206d3d7e7af8558a8d71974a3580ff223d51ae1f383ed227647d41c754698112466c90654679cae12d4727528b80ba4a2c90650fda1fa4c1a73ec27d1cf9356601580311ab1519631f9182a2bb457405d5463805e00ac6a6542184e64d52699c2890d0534b669684bb284134b669984b31a594c9ea0693269dc33b849498e92a8c315d424c545fa88e3762a2ec3810545516e0e881d328b344ac2755427a84e4c0a98fc05f263d515e044805f1c1151563aa8766a8a7163c27b545180d622127acc0ad1eb1496e032925aa89f09d499351198a964462a26c05f0909512e0188470a8931a448cf456f8b2614a40e881cd0b2615bc0a8544783a2073c2a68188a88b18dc3375443844e0b328e6c1d103a6180c8e6543f80be09dca1f544184d650fe0d3808aa48707440e99242a87b163c325864f09ed50ee30f94398dd61a02a1bc6d50cd5021602d8195010950d605680baa867147c1af5431898213d47594869a2d62024044480f90d2203c8b5542fa24e1f72a16c38123e550ae74e84b51da150a62d193f4a84f4a44044542585c60c5aa11c65104a9461e170864100ba0c5c8c3823ea8431304747541f8a960e3aa0ec2bf1281506e23284f8a82b07440e99414a833029433f84dea82f466c0445415845e082c2f88026a82710842244d27a822135c691cd2304ba09cc6934d239c66099c6915411a82209d41348e32a82338fc12e8e5ea81f18e48c1540da24e217c335494183a2074c4a0893f004d502e0ac81ee906b14dc41a921e878305340a083c0a81309141db82a08d53051c1de81c08d471a8c3548606a80f165c86f8740a80b083c10682f2830316649bb417b82f60604013540385660be2a00c46309d14ffe21d85b7030607ea0fcc43b02de07da0b8c5b702e207e29fec5b702e207ea9fdc43b02fe07da9fcc7b90b954fde33a848f09b54fd60f993f38f72171a8f4c5090b6612242b991e70aae1c4c0a991e8969b16842d18b4ca7e3091417b53ef81c6044a9f6c09302294fae1ee93e6a7330f741ec824727310bee050811685ef0bec1f282f6a7d305040f153cd882e4f329f3c0ff0d8a0be29f2c7570d864f7a9f1d2bf05e94f8621e872ea7bf11043a953dd81ae078a9edc51102454f6621990e8a7af125427c4453881e0eec22953d580ee09429e9d26309f54f4635a93cf885e16a43a353cd827e07a21bac12506e94f2e21990e6a42717dc90953c9848e09341e253c7870201ec88e53c5881e4da293ac75b24e944960719124a78718ac11653c1848a0bd287fc0d721fd4efe12691cea77b1c8439286a58d561a9430353bb812e045a9dcc4230e893d362188f4c905f03fc1794543905e150a9cbc41901aa07a4098813d012202848d89396a76303449d853b7855a03fc367844105f14ed610f8356a7671ad43a353b1818a009a9d7c0f301654eb610f8298a7570c9c1ad45d78bae17442d78760a7531c4c0a98390a74f46dc3a253a581b2045a364c253221a1b2427d53a38cae094a9d0c6c308820bd403b82f8a73f22743a3539d8a1a048a9cdc24d273303dc179539781aa07a416982cd027a18ac1185395881a166c9c9c6970e814e4609f835aa71f087c1ac538d88224da29c5c5090aad0dd6381835a846f08dc1ba53898af2456a9c3c57f22b54e1603b8026a70722643fd85c2a7031ab49bfc0d905a542fe2d890bea6c710fc9b1537d885e1d149bdd0b103e54de605a869705a54dde09481dca6eb0d7c9b9c3eb059d4dc61f282cea6df10dc3ad8454a6db0534852536b8fea22929b4c43308a94d9e21982f8a6cb1c643a245d38b56174a9b1c0fb22454d861df84568ba715c42e9535f81f60be29aec65104a520be41788a4a6b718bc11650ab88620eb48555359809e08aa9abc1530e260e3a7d0c24505e53c8e1d986889e1718941164f079f423c2c03580691e0d3c2e7d08f2300ce3c2a7d0c05b00ba017c7d0517f80ba12b4323808b22fe12129aac61d25cd472e0d591caa6a718949a8c045045d4d3e96584d102ee02a2965c4d125954d36984833b22614d2e02c8084a5cb068497287c5011942f603a90bca693047c89553478bb208fa9a2c78d01193e5603b8f94a68700bc8c99326a68318ec308933f8dce19b23b9c53106c61dca7c0c0771f014cf63c68865267718ec3375339805a12e48b55337809608ba99ac4c10ce14cce139861b067e02143e2821ca61f013c98753318c3a3f1a997c5b721754cb6318805323154cae027862f06aa08c2994c6e70ce14c9e30892e6a64b49b404453238862439a936c78d24d94c863ff8448a63f18e4257802f0c22471a98ec03101154c6e3698670a4e3184431a86dd24e24b9a98cc02b262f01640445103850a440a263c54d098e433a8e3d1c70111151e2a385450b29410e821821c90cf18d4433531580a647ba989c61b25cd47be14491eea41b) (ReplayFast.packedGroup 6 0x1f3404f81d103a611c48958fbd1da2395c30887788f9b027c02b807f00f21f3472b48059cae017404f84f50f9b364ca0b88568ef30174442447181023b4431a86dd1cae0174a134319813e35cc27f82591c360c643c4910508e10c66307902d01120c6427a92931da10c6602c8d9284b335cc27f809f1b5a3544007804d0092012c6a486e71b4a13d46d8860f205a4a4c9818e451b8a18dc9728efb1d060e0c12c82d9100a202c40887df0f1e1de418c808d043a11140c987cc900b4a4c90588051dee44647704db1839e38e46db86111d3a18d4336885f10ca449c3c69159011a02147398193285a37626d2c6e7009a012c0248465013e386c6d28e391b6e3634308805901121e243c6912710ca0874336833f0c6e18d47508ea51b623a726d2c6e7013e457c0e78811220a1e3c42f8089011a4c0c02c805b032618dc6be8da5071247ca6d8c6910dfa189c8cf4d4989fe3544024800f1b5a35cc04f8d490112023402e805b032636c46e994470346396a6a4c4ff1aa2012c02680131b5a35cc04f878d10ca397c732878d10ca1e248828465013e386c7278d490dce1a4432a920b260639a431b86271cda1bf43034e65813e1e3443293409cbf38e4719860f0dce18ec3364d519b5a35cc23284ff013e386c0e881d32926139c72f8e6501121e243c391051006457c71c8e4f0416215c01380791aa139960e881d300ae0174013820b1c65397e27f8dad1ae61194a49809f1cbe386c273809f0f121e34882886522be4d047274e5f8112392e02e8df89b5b35cc23284ff0102386c0148031005e00b4a4984e71c7236dc315856f059608cc1a582a09ae713fc70d8d731b3700c42738e029ae7366c6b98eaa88e311c46b44d9b813e366c3c494569b3744146cd915f1c05366e2738e1a9ae7027ca074d6989ce3a3a6a8c4e71b1913fe04f892309fe366c03b8e4b1b5a35a46a88e53260a39926b4c09f1246366c03b8e4b09fe36b46b48e5f1ab200ac0168d5d1ade3514a28860d0a4a35ca72fc92300ae027c044878710063ee4170809f0c76460c75c4d699246015c6b48e5f1dd600aca344e4b9246366c03b84ff1cfa392c7598d691cbe3b2e015947a9c97027c27f8d9b1cfa248c02b8e4b0c72460c241802b102e358441286e70a05392e04f84ff1246015c75586e71c9539f6a188ecb095e3aaa725ceb31aba3aac01584c1264938fe32388509bc31a443a586ed0da136b66d684af09523b2a6d6ceb309823aaa6cdc4ff140d352672f8e652526393a074cd931bc2358472b8d49005602b416f80e89a934c646a4483190621d024a0c07902211e6e72b82df1b2513fe49180790102043204fce1b04b6027c6d6945b128215bc491807f04b6027c6d689410ade248ca2d80771b5a163c27f8691013e096c1f6859328b6350c14082731d66366c71f805f0c5615bc4918d690036003c01580ad233e08c4117834d056e1c0495482d901d61e6c3c994349a870a0473e409fa87a027c12d856f1246003c94b861f0d5a1a0a691c4cd09ed15be025856e813f027c12d8d230ca2392c6df8d429c97027c691825b04e619447258dbf8c3e36fa777c53b19593a2e024810e9b5b027c68f49419be609ec70b483b82ee06fa2b7c62b059608ba04fc56f1bf201c404f825b12463bbc4a0456f813e09946fe409f84b6163c2c9856f032606e40d794991ebe083491a8d4d0ab251c404f90cf1d16373c7048e131c4e01a441a409f841a06bc0dc81b503a2074c24d809f2486009c440846506c6373c7048dad00d2384c29c883aa8e306e42c781af0b2648d42ac92cb28e13d7e2b781af0372096c2c7859328e651fc30f84d11ebe4b2aa39d47328fd526e0858922a933096c036807100e651fc2c794989ddf0b2c77754998b8213fa2b7c56f2823003c02089228adf526c2b74d2780da281a2b7cd272932096c054892302165274a0884d90add52760e8858f03a608348cc4d27a932096ca4d80a91a9a0834693549b8b1e4592a4cc25b0b1e18ac11782cb22ca248aa4bc8092535410e30d833f208503a60748786a92b099c16f819b06d24d2c8cd823aa92707440e9820d00fe009a8c9d19304355246018947aa91f0a0c0cd808ca91b098404440e9840a1e64401823f047603a42f2815d0ed5522e2d481f2a86312a4a1854898c1609bc33654279a5a509c74754879da2483472b54858b3610343a05483a16a11221a4c07f06914bce25392f2a2c7163c8b1547f9c2e09a46fc545b84ce0a0472f542f8b1e13f2993c63b264d506ea279355a85e0c5a941c4a9260948061709283241946368c6812e90b712b442d4eaf833a14e48bf4e97807a187490093549d173a2ca0d84a1096e3aba745ce8b1d2e12ac749541b9d66127c76d5199a836009a491c117124608348cc541588ca13da777c045282936fe3788682928337cc1388dfc9247045c27783f107be0f9ca2d82cd2906248c17a94531282096ca08861f287a1344343494192823bbc6a449419b7e2502491c113124651faa41c113124651fc70fcdf905c2387aa3fc4f51c11361671982df1b0946666a684ea9b7f02645b84d4d83a2074c2318047004d248ea3f847d07be0fc4a2d82cd1c1a045c2778d4d28a64664275941103a2074c02380271b7e520c6f982bd014a248aa41c94f1ddf0af46f94dbf87be0fb425384a51c7e)) (q (ReplayFast.packedGroup 6 0x12cc436439389420e4a445c05d1115395e21693b29ba7374c3d4461b8c1a51122c9c61b0b25394e01790fc9c9f169ca054085805a0212725c5a926f9391620b93909c7310149bb4e1b882a4e3a70bc27524e1384e13d931e86c300d498341cb80c60d8208ec1cb02390c9610483248f43117c3d044e588be13923bdc45f0ef538360cb92189b2716a46c94d878852361a4c1c40d130500ee01d920a9c1306b49e34df980de472a163c04b058d131e03e84c69bc309a48fc484580d221126eec4352245376620981e483ff16ec0ff492d8c5624b26e9c4652925373e02991069b8b0a549a9407f80fe433a6dbc05323a936b621790b3113a36b26d8c43527f936b62d48d9303e21c4c0a9855884931104365824921e5369685281e70162445a6cdc5a9112242cc44e81f31b2f0b8c9e74d93885e1d121bac40d0b361ecc85b81dd06ea430a6c6c245239d361e2d293649b0b16a4859889d03e20db43a241ff887e04240ff4d818b42171a6bec0d5279935ee3b490249aef035c9f44d678b3e16642e34d659ace35942ca4183830645ca6b9c0ad006646326b7c5a702b207c26b4c5650b9535862d8875d0ba935762dd8d5981fa42ea6aac5c7228e1d126a8c4391f4135262de84430ea135160b7843b071534b636091529a4f0bd417c80b127092e1620a937306b1260e2cd81de8e9f1104361874e9283110c901492d80960b2c11949078c4e5122461c60f23ae00c4816489f80ba3ee242bc62b059208ba408d105266120168de92ca8f53132403f879ba37a227a37ec06f023e06ac0c6431983a2074c18c46458a961cb22c9c33f043913fe035886684834ad411f409f86d20902014c029013e347a266c3bf0531027e04f80e980da526a04fce1b01d2027c8b1941103a2163c0e9892309ce174426684652926009c27e8e0d1c060f9c1f882f3096612c476d8d971cb61bac16f89650a02259a266ce031c26127c704409fa82203a404f81d10b1e074c26684ff233236041f3820d280a258c16f8df889ff50440e8858f03a602948cc83e7041a50144928df905be3602266c3f10b1e0f9c2c981cf00e60254038806f012602441798557170a1ea46e982df1af911b630e84cc87db187401e846c81d3027c07484ff00e6133c23294112926074c0e880271246386c27392430932153486683ed07ce0e54322858f021613f48b08e168c8b248c0858e031c1a073c32280a10966241c4c188c302ae373a322c3e707e20bcc496892509661e6a27fc0291a3e349c2c7949b09f111c60358470899b00f4908446da4160cfc92742598a023832074c0291a3d037e01e861d043500a670d825901be126c8b0945304b2386c2c78029124601e440284fc8053037c70d84e708ca00a4a4983f103a20f9c0e980e900f213d4a33942b004e0bd4170896881d3037c24d8e1b04b2193c30f9439285d037e06f84cd1c11037e06f8029013e386c232949309ce11b43228e4b1c061194a4981d303a2009c10584ff006202243c38803241a13d4074464588ca00a4a49864500ba01646c3464587ce1194014949307e20bcc0e981d108da009c10591cd01be386c273809f0dfa20446c68e4f1c720b7c0178963011212243c38ea910064a7c1b086451d4920461058e1b09ce11940149493013e00c404487890f0e441440184ff260e45ac6c2934688db037c12c8e1b09ce11940149493013e015c03e88050dfa15bc1498811006202243c4910508d920466ec8e4f1d3a39cc320888a900b193c30f86eb091a1a0237ec0e90dfa3a3ca438031282d03a672280e91d391bf636f84ff241a40dc3e944ff9c66393c074c02f0ef1037e2668029013e248c06f805700363aaca49807d00f203a206fc9230102037c4a0892300ae133412c809f1c3635748b0802b01121e2c41284fe81bf13ac4918057099a096404f8e1b0992357401580890f0e1e2c401882509fe192c503807700ea394c6ee8ec301be48a475f44ffa8423ae2266c259013e386c23e805f099a00ac01684ff12463564a318d451ac214849878d651aaa069c04687870f1645a4412921f1aee1934a108d6f01be35ea27fce1b1b361336a3e84cd1c36096430f86910dd6036435844cd9246096423e84cd140e01d403b805f013e02243c3916900be51ec24084eb1ba614e42698e5a899b096470d916128f9037e2c78de1020e13e2014c029001e248c70d825901be514a238c647257100a60078923009a096470d83f107ce193c27f8235005244ec8fa84cd28760bd42388e0d096a380a238c3ed07ce08d41ca8e1f1c4e373c1b88c268053193c0258049009a00a4009800f002a386c30f86fd08e11de60448789220a4c1a37ec04d1d8e0174014809f01121e243c39105100648348b5804b1c36187472280df8c3e1a4437580df0d6111c6763805d013e386c6db8e391d2611c494d928b26661e1c74e8ea110061a4430386fd1d4a191442884f51b1913fe70d82591bf213fc3bc47cd8c3a4b923bcc593001e248c02680490a5113fe327800f0c3e163c266943b09fe51ac27e44ff851a4bda238c1a308e23a4a12cc0811c3613fc12c84e71a5a385a238c193032a517a18cc20b0096009a12cce1709fe386c12c8319006235a218cc2591ae613fc18c8471100a11943bc447189fe35cc12c831908ca11c43bcd493009a3a3a238cd7304b2) (q (ReplayFast.packedGroup 6 0x4492684c4051a12432453954f18ebe4e323a4c5a50e9153be24484e0a9d71034a7554ed874a50b471c54eb9142229ca74d4c71ebd539e105820d053553962f586d0a1d310d487451b982b646e2a71c32d071d432609490c8a9c3104422a488f895a191c44754df8c9e181a17ec24505f9537621c8245076653743df88a51b264f3c38986b327c553761d9842f0b52522c0f880e302a6536e6a883eb1b194fc636293f0a98f1034a6354d9816a511aa6bc32d1b1946e621487192372361aa6ac12702561ddaa69c24d05e553463128230a99f42cc44e930707d64492a66c2ad21de22843dd9124a997188434185f70e211b5e36b8740a99305dc2d99208a98f1ecc85b90c9067a430a8b9c65122e553163ff94c3883a1122877c40d0b361ecc85b90eea24b10bc8924ec3884e3b0aa60c5eb0e2143be4c190ef0e8152fe3d981dca97b014c8c454bb8c421c42a5cc8990f0638e2025c04b25a152de025804906ad52d665a8d0d28a71c6467a470ba8a61ff2383c70b0bba1c1a365c19103751b1e36386caa96705fc4a050678e5a419aa58c5a9085e07c26c2c42f1b09522e217948aa95f19d424584dea95b518c0228356a407480c66854ab881e46aaa54c6c509f9042608484f8a94f16f408494a58d9e13f2065c2b3019602caa51cdcf09d92d560ad815716a9528635980e305ed4f4e9e982f6a93f15cc284949d88e614a2a4dc6270d614cce9998746a9330acc0595495841e083417a54938b6a1d527dcc4171f72053499b537ba79e10bc2d4937aa8c70d5ca31822ea91318ac35847498e321d22a43c5090ae611cc293547f8c3e1a0ca3ec5f50d6151ce44e94730d664f3aa39c737084e0724859889d29160dbc07187f3054a0be2a38c17f02f2009a366c6cd00f60bca1b7c4290b52364c1b781f0a2a71cec8a946cd8d9a0be2a35c5110b291eb63de87ad035151a60e690d4a66f518c99b8356a8cf038c3599046a60f16a421790b3113a4c1aa31c3570c5e0d6aa2fc43b07193b6e1938edaa8b742cc727545786b218ac8ea5453913a364aa28c62b21e9511e34b84eea86310dca184453886e1d6422954458b72510636084fca18f431c861543f8b7613f2a1ec6590e5550e63c188a48edf1dbc0454f4f9faa3f947a7826f1e2150c63ac928aa85f3f547888fcd04de3f929e3c64b278d50b686e84488d9b1b3444082f2a81f05cc9df5365a6ca33421a2c415068a503aa15c6570da14c7e3898153263d509e20690c8a8431ab437a53198d4a1a5634a8606a51f1d7c22b51cb885e16a498c93ce9e771b3c947865b23952e162178b849e4f3c9c1348f3aa8230c9c1c5540f85860fdaa05c1fb00ea42eaa03c891113a361a9fecd2b04fe34e29e3c64d0ea94ece24493b2a77b0fac16653b38b6613da9d1c64d0e554e5e2d3842f1b0e058c98c52b5a56a09dc1358fb4a56b3c3c12f8f0c9fab3f54136826b1e313f567ea82831e1d35160b792b51a8904062dd81fb020242ea95ac38f0cb6095403b81f6a163103495a4b85855a0bcc87980e30d6642c4a45422984522e129c8c2f905e6195c9c7c07111013e460388f90a16342c49e7437782ae0dda9c2c15303f54db62d9843d0e4e4db29bcd3a326f14df62d4914ca6f344349ea84faa6ef10741d08448a6e7100439f536d8d821d529b2ca7507522f029abc7311c614c163599304a6a716cc03f5347828e0d729a1c0b5043e0b4241dc3b1107504060b38100a6831ab4168528b8d824a2a999cf5f114d4c7e6c99319a16207c2983cd9326ae07c2978c5bb0d8a4bc2982c0e309f94bc608484fca5db08448e652a988464aa2892d3cf224a522a972d0f113054ae63b48e2ea56b42dc3d984150b360dd44c1874107d64de2956c73d05620fda954c89111364a7e6c28f5ea53305b49564105828e0d5a080c10502014a2e2dc8752a4e3038416651e38aea14248f1524f8b361d02921d0b70e8148a60839298a197074419490caa423166c206921103b948662b081c2a42f04fc72283570c5e08bc02581e88d934f543644f4f9e9e4f547e65211a1e2430a0a4c07b04a904de09b8149004d480e65a83a114e947e61ae8dcf0a5d46fe20b91bea3e742d40f950d7883e1084592417b82f607ea339c3eb07ba0fc43394a6994d2058c4fd4ca98266009a59ec1fb21ae0632523ca471952056459e51d586b20d6c027822ea39b0ca40134fa18e4a3e828e5c2f522e60be2397c6590e5d19ce871867307ed46660259296a2e701dc44051638d8216e421e93bd0ea945862209112a2a70cac1fb514988c6119426d42d585aa0d7a89dc22905a1448ea41914ca23301c4128510788e6160429750fd9c5e0bba867c0b509dd40de2de84430ea940b6384887d10453ee60a681e88d971b2c3034fa18e42181a7b2c41d21bd3d7e3c284489ebb1b0c33f86f29df7169c0f94ef781c213ba775c41901c20b4a770c6c70d293b6e21d83f69da311cc2744ec7882e4db2761c1630b4e07c275fc415029a3ae607081e89d670ab48544eab891a13ea16ac3eb05a91af635e86bf0c0d3aa66be93969d4b12747ae4ea18e6e4522461c4a1118513fe25384fe9d3b099c9454e9380ba5252747c63b29113a0e20094069cfb0174a204e73895a50fa736c275268539a601e921690cf129c4334e658c724bb272fc28925e1396e2598f6490db) (ReplayFast.packedGroup 6 0x15840a3857503760d6cab981530e0607d4abbd5730b8e55d62cb859915f555ce2d085a30b3e2d6a0fac847109242cc85b81f5152a430c5b55571884235ba857c37513060fac857516d884245b2ab7c07f09f555b6a9a8686aad7163427e55698dde13eaab3c5b30aad06461938190aacb01f424c554b8cba181a5facbed272e2fd2195c21106551a56823849886570fac1958694a633373c27450818c0e0ac498c4f39a1023cb4aa58f38aac710240ee4d818b423604211939fa73e211aab0c3e307b20d62aafc05d11295536105954caabb138426f85210a3e118c23b92ed06b5556e2118ea0aab31194aab551daaaa30f4a8e8b50aaaf163427b55558b2e166457255538b6650525fdc40d17f50ca600883290276518aaa8c4c11c2d553e28686c8a3670cac8d94edb839e3b6a9fed3fd04fa0a0473f525385c2494aaa4c3ff03bd4206aa4907509464202aa6c20f059d552e2508f32aa9312bc25d906aaa8f1a5c01452c18a224b02aa2c65d0d45550e553948b150d55062179428aa7f05dca08553d8c4218941ac52538c82494a1bcc42906f14e9e38c8cc886f34e9c1bc553b886210cc886552f971a54745885521858a1d8a6aac5a11aa9516e1b58ba2a8670b142df8762a83b168ca1485c7085e109c4238cb128b6293a162c5b90d820b1427e5241aa66504a70fc15327e5122e0a7822528665482162c2c50d8216e439c80ff01f203cca0a84f70916387c08580e92a7d387e36085b909ee1ce4245952f09ee505408b80d301b2387c8de92410b29387e01483191be6387ca0e448b89ee5054052867f09161bcc34b80290b2a142c351820b041a0a72602c1df130610246025535841654d2a90c14f1a47089402a42c58d8216e416284fc96074b2c08a42c581e603e42dc86c1282a1ce41628b030de61a5c01491bd09ee165424c953f0a1a17ec612c0d3004d2e6e193843d07152c0e36085b90de221de274923d09ed0b16a9d82c50216135427546c9865221da162cec701fa1d64a9d85730ac21b0407f86c901e603e407181171a461bcc34b856f0052459c1628aa58b2e166455242c58d2e16e436094150e722c0c20a952101a20b146128b9b239a2c8c587841b1d052c0e5818b012a0610ac5c14d23aa761b042dc8d22aa771b042dc84f72a7603e4a9e86c101e616e4a0a87390de61a5c0149541237a034c9449241a4821262aa0c6c12a7a1bcc34b80292a7603e407985b9282a1ce4a9fd1bd09d64a2424c847b2483143492053518c564d42960c329258154f6a9d86c101e603e42dc941509ee193c91e86870be61c3c297814f2a7954ee36085b909ee54ec0859150aa7754ec378923d09d146ce38691b28d9301dc364537da6fa15942b48ce486ab373c29483550a4d54f609d8026aa7711cc2715521882a548295ad2b51e2209cc7db55398f66077aa9bc0a5022932a60248ca8aa5f54bc8865535841a0a62364c5b90d921e7421e8754a6eb10549ba55218e7210f4871916296472d24a908b0c96032c045914b03a8522c0aa99c3ff07fa100455a53f38b464fcc0f851f3884247caa98ca0d0ad22ec2a97c6c10b724db421e84990e4a1d52a96c07500ee5042a95d105246554a620b81cd239b438c8e683f69def1ab477b4c25a852540c21584271849549e06b81e696072c0c591cb0516460bfc58b4c05980a15a451155258b4607caa91c5a308421ee62e487b903e554861cf8b40aa3f520c0f9551d885650a2a8dc5a303dd2e6e5cd8ba5160a169c21393f49607540c580d51b16060c04580551b860a0c2c58955038b4610849fa537d94da158c5315125913a42cc1568439224905c607e817083db10ac0e481eca49f0364277502581420452684c43b1ab933ce211842116c532ce07e919c96bb10ac6b74af1878a115a3f3c07b0aad04b6683812d0fce4e341838c4a8fcf04b43f38d068fd30ed422b47e7861a3042096cbc10fce10dc885812d190d0dde20687b3216e260c92780b529f504b61b993610fce16e421b8751204a1c4c1bb812d0822312c1818c1086ef2bc45ae8a73189210ac6798cb306ee1fa43d98d0899e729cc8a78cf31ade48ac68447e7990e343422b8d0721fe0dcc1df87e716be16a49be8e571a162bcc62584070b3629d421994732a054df645287bf26fa29d23f3c3b319690dce2dd84351ab107b685987e70fe607b41728372aa33091441750eda1da1d02a81c7b11c7152e62cd94b9107929a618f9502948f29a452355178c3e43d2a8ac62f0e211f1604587c504353f3631584e896ab3f341b88f8494d32d54534551389ea136aa88c211004600640c48394a36f0a6c14c80a70d011d261de8225013a0a6211bc4290e321d248db8236aa1f071c0e48a90aa1304f4a8454d782d2535a9c2c5bb270905ee2db817aaa1b0f8c99b4eb988323ae2a66c41108665332a85c3a319a1533e21c94cea7874f0c8ef8db709e136b62d98dacaa1303740f1550788021d02a82c2db06e51bfe32c86feaa070a9c20187749dd71ab47754377863e0e741bb531f8872091421785a91b1a4c7c1c654e5a1ea1a44a725501a98e1eeaa7fc1210b2953f621b94e0a9f71a5c168422384461abc16852098e4e4822a7cc43917090d0e18f8342a9ef10e4879533388464cca380c5130e0153d6a758746a9e7166ca765453a8a632d2864d0b3113a))))) (q (q (q (ReplayFast.packedGroup 6 0x482c7354da39bc208f417094d71b1e482c6d154d7aa2638828f3c28723cd0026143800923cf382c0358dfaa2af39dc0358e4c984f39640358eac80130a1c14880091bf637fc1b58e2a80130fbc1f4828705220e3412d949910060fcc8ab82f3184e479c6f082e11b42195497180091b1d479e6c482e31cce195497180091ca1309e0528c26a2af0a1c12d94991006455c11e8dfaa2af0a1c6fd825b050e0a4417083ef07d20e348fd859129ae132c8f384f50dfa3b8c74f91571b8d535e143829107de0fa41c68ca6a3f715340d891faa93321741488287052a096c1738e18a5c71cf439d820b08c618c430352618c2611aa910c2df09ea3672513ce6106d60fcc1f4865505ea3bb41708c27091e029c2678c29144e3b7429d81a51bce1bf46e0513f88ca398473f873d07e61cec1fa858d07d20fbc105863109961bfc3038ef1071a19541b582f51dda0b8461342e78e7a1cec105922108ca0b9c31886070caa5252173c2e71c9a39d431d8883a9ae4c0a173c4650e7a1cec10588830c0e18cc32a82e7227e3a7a441c62b0c5e220c31d8e631cd61b8c971488391064a8c77a5221a92a526498d922105b249842388e8d26061b9c7565221a44239dc73a860f1cca39e298dc6390c763952910c73d0e724884329931b0da1488693092211d4e3b043078e651dad48861b5933b0c1e488474652619caa498472854998e7a1cec10584630c62181c3198653293219c43738e58a9335264a8e86710dce3b5c9238eacaa3b19c4a6bc6e71cf15266a4c806b29ae39ec744851f0c363a1aa6bd2a329ae3b2477386e71129535e28f8f01112a1b9c76a54999d624a8c28f8ebca92b44fc9948ed2a91b183c3068ea2848309a40358240a8af0afc10d52f380c609a416f8240a4c3183c25091d6a457104c0f4448780d214fc24342418c760902745c0431d153a8635a8ea0a11f102c34e84e0906f16c421a81fa8f8b0afc13987c480970d3402545e3a1ee14e42f1856d0e1221ec41b47ef80de010c93047ed8dbe48022f0c36907561fb43f788030bc11fbe3f787ed10f6200c91550838bc61c2283dc2bf16e541b683d907f20da12c4841507ba5e641ec24e908ea5e711f425292f2a8671ab4927542d86c6200c91351a38056468aa0ec02f29194fd602e91a384ce0222407c64723451a8601b880f0d414c6625884a520d94bce839849f20fd48ae38485e325a547562d185c9228e364a8dcc40f2ac211422e2d1010b8905ee21a817aa173055c21393f29f0715c485c42d5882a087c16a4f399c7248ac6b74ee1863e46e2739c3bb21ce366e22b84370ebd349e2088f4c980b10140ee4bfb80ee508a34ac69509f52eae2168d5483eb07d4a194b9f80ca4bca5c6c02f1ce521b6134886c97070ffc5fd4b7f876e535a15ac2b51dc1164e01c8592830310140c04b1182065262380c3310e010fc61f880290d2e0f7c1694669a80a19a23e7c06b0f9d2a96a4a8d26905312744144a9d82a62e7a443c0751f05176e31a85da906301ac44347a788b61e9a270c597106107d687f81f486570ffca1641f58b7e548408b80d9153a138437886ef06560ee40fa8ed1154a4df2580c4092a721eea54ec32b07720eb408a811709c21bc437780e3016a0dcc0fa82c5153a2a962d98876953b55dc9fa8849283a1ecc58f957b1529138619583b9075a045407f93d501c6045c1b981f5058a138437984f52632459c5528f3889c315bc8b38aa523aa139c27049e193c2159454e462188c6119426e432ba74a0caa270c56109c654c2114c62104510cae19586ef09c20a8408a82c50b7e1d8c8558f948a3b107c6cd44e186561b1437786b303ea0b1428e8117022a02d407180fd09ea3e04a1780d716222c045528b7f0b8e2e0c2b0874709c2228445287b30f7e3014aa14b83884610b45c14b7f97562dfc1808b8ca73f16849cf85c69e9f1534ab2451d86561b1437781f5058a0dcc08a90ab01c613d47c08f4f0a3a3ce68ea856109c254c228ed0ff154913ce533856314e10caea19840f022a13cc34b86f100520cac08b844f07c60fa4a9d94b70542518ca2b851d25111b26232820d2a890cae27986f1022a03fc0718373065607d4270811709ce43fc27b85b326fa3ce4a8e44f3822a1bcc36484f32aba19fc43b555d8de61b24327811501f2103c24c844f07ce0fa48de552f9442159460546c9822a03cc07c8373081e07d427784e9280213dc026858b0b6642ac976818b0d9244ac1ac852506ad4fd62cb859915b22bfc5769397152d122e205873e865716fc0fa811506564fd42459520aa1b165c2cc88f889171bc41508697005203cc07c80ff081e122c855910ca7eb50cc195869700521bc408a80f301f207d42df840f091613cc207844f27ea0fa428b53f5881e045ca86844ea3ab2c44a978b0d085e4fd2245d5572aba46f42c1432b858a16fc3b186f3022a03cc07c81f50b7e103c8ea86772a6a19fc33d85830b661424a0a832b09ee47d43648027296e122a8eac40f0de6045c22783e32a7a47542919336aaf710240ef4b01908e212444e87b316024f3c5e88983154d50e6a1c90a2962316842d18b1097f710245fd52438802490a0fac2c50b7e07d43b152bd841a4af2abccca70e323392a16d42d03bd4b0609992c083eb0eec860840f0776113c1f1811501c6106c1b982c521fe) (ReplayFast.packedGroup 6 0x269e0158088930b19fc4d7487f8e7a1ce436882d908e1213e7588e951dc6195497147d589764c722a9d1692539121e305943684770fbc1f4838b0012096c1f9858d0b220a8411d85530c6619dc325864f05ea157c2438e891cde37bc77e83690e65121e78383e907de0e2c3ea84870a7f0fcc1f482f51caa309c75d448787e60fa417a8739090e3754733836d0a7e30ac65886b51955121e047836b0fae206c24387331bd51f561f983e905ea0fbc1c58e4d1bae39dc74283710a7e30a22a9c20b07de0fa41c580090542189411d873d0e764b8c30382a108ca0fbc1f4838b0faa154c427887f1a823b042518ea690ff26441b583711bad213e6948e55094639423eac46507de0fa41c5825b093619fc3ea88311ce23c0c421c36b132120c61f083e90e72113c3b047d59c9a375c73b884f1d11154e2c6859108ca157c1f783e907161ce44c289a713661c647448e6f06d237ba173c2e71a6e3ac42518e9485cf0b9c69784ad1d190b9e24f84b91a6108ee39d87392745002612d873b07d21ce41f782870522002411d855307161f54a1e82e707de0fa41c5858d0e7216442ab872c902739ec2558e7685cf433440992e30a3e14841738e771caa38546ef42e7a19a204c290851f094e121432983ef07d20e2c39c872d1f0615d498d87391062200c42e866b0da61d7c173483187c20fbc1ad8843106237546d98e6b032e49ea421ce4d1d0a455c906483180d6210c9068dea90270fbc1f4838b102612846ed8e511cea0da472883f30e760fa439c887505ea1ccc74f4813a6360fbc1f4838b1cee39546ef8e8d1026183c401885d0cd61cec36e8ec5236a3aea3eac55304760024148828704b637a45138c610b1a16442af804507c20fbc318851f0a420d6c1198eb90faa3a247378def1b96383478047d587c20fbc1ad931b07d20e2c3ea8e4d1bae39dc6da8e8706e214fc08c883118ba04a456a47d5a6361f546ea8e551b6639ac1b6853f067a31723eac36b0faa37b46d48ddf0c1a0cf437d887f244d1f5640987d51056372429f8e159d7a38346dd4dc986d647ac6578c5d0e361c146e44a278b1a16442af83ef07d20e2c5138eb11cee39546ef8ec106d23bba6f4c2870522154c004849b0b1a16440398de90ab24c041f983e905ea16342c8855907de0e2c70a8dff1c5637446fd8e2106d614ec614c2e118513d8e70a84bd1c1d37a62a9823b00120a44143825b1c1e37fc7158dd11bf612cc373863710263814401851f10ba388c306866a8aa7002424d8291050e0fa41f7806f0aa64a1c1c68de90a9a47ec980956a9bd3002411d8de91dff3bfc25b84bd1d213bfe74a84b31d9137a614382910012126c2a992870476096c97186330caa37a472e8e7b1dce3b8c1b586dd05c208f43e98803250a21742ed4de9850e154c97186550012126c1489287047612f46f24de7982a31441808cd69bcb0fcc1f482f507de0e3476b8e591cf23b4c613c36b0e670b846154553850e0a44004823b04b61ccc2a98c610a9e1484613455387d20fbc2a9838d0dfa1ccc6138c6198c2129c2598e8c98c33ab42508e90984f4c6c02283f307c20fbc318851f06b608cc9c08c61094e3b5c2428e79184e39646de8ed506d61bec950833d10fd31861f083ef06b60fa41c68e771caa3b046dd8ebd1d5a0dac19e86e718c1368e2538ec88aa7154c3994d8b9b1612842558e949b173ac425b8e8c8e671ccc513c4ab1c291cce75884bd1d59154e705873b0e7212842538729008a0f841f785eb0ca6309c72c8ed31d221b7428f852124020d6c15b8232890b183476a42e78dba3bfa11dc2951c3100261488287052a096c1f483ef2932200c0048e7f1cc20b9c6f384851d6a08ec86684cf1de20e345138f4e890b002414a9499050e11fc730423b80120a5412d949910060a4473f82871cc20b9c6f3873b0e7212146ce82df00c6072c11d808f0c660d8c2a98ef0890b0a541438291001244fc232825b2932200c73f8e610e7a0fd42c6820b09ea3bb432082e1047a12141b586ff1de112162c8862f0a4d0b9e033884306d2483475a823b24423bb2004d49922d2200c148828704b60fa41f782e710be4414004838b23ce18ec6f084850e66019c969920d1b163a1473d8f6309ea39da399c73b0b1a1ce42c88dd71afe368c6f78de51bbe155c0358733241a194c6f54de58e7a0fd42c6820b08ca196437f92e30c5618bc6ed8de924c237b26d1cde506d6491c90544859bc218ec2428dd71afe368c6f7836b244e482e11e8ddf05c213d46f54da3a19a46946ef44858c764b4c9028e89219a469473b400984b60a1c14882e710be441400486330c76368c98d400984b65264401873b0e7200248f38de125420d8c90584850cb2154e2a98732890b45a412d8803241a4a841b1873b0e7212143998653234a3aea242c531090a382a905c25b2932200c90682912416362c74284f508fe39da905c25b2932200c9069169011e369c77e84f5234a3b028f3c2871bf5368e1f783e9050e0a446d1838d08ca1cf439d859104164b8c3038e510c5e39ac01d8db30dfa15342934da388ca1cf41fa858d0416196437f92e30c5618bc7288e6324c239aa004c25b052a0a1c148949905ce217c88288030e7a1cec1fa858d0e72082c000800923ce119432c90cd0aa64a1c37f92e30e6618bc1b18da31ca2)) (q (ReplayFast.packedGroup 6 0x182c1378e91041618c41a58e588c17082c748863125c60d2c32a8e591da64b8c31992bb00ba2174401847d0ee512160d984650e7a0fd42c6820b0c1219941a586ff1cb23a4400483e907de52f4242834d0a3e0e3473d945b1dcd125e0d98645001234e46978dcf092e199430586631a761ab45e34497841606cc6978631069634a497186551a7a1634232873d07ea1bfc6a086451a7234d49718633001252f419984bd0db634dc28f8d3f0df61c2443d885f04d219aa0d9c4650e7a1cec10581b30c0e125c0d9867f096612dc25d849b130a34d22a7cd3d1a520fcc1f482f504d2153a4c2c20b08ca00241f983ef0b2201141178ec923fe4a04091802727624eba441d28103720d6a0d9c67f096612ec234849b00120fa41f7862f1a6a3bfc76a804500e602a48ff92810372378c6de81b31cf2383472c45e9a9aa17a233fce190c8b082c3128caa8a9f0b845c041b3a4c6507c03f40098a9e00240d9820b1f9a0d2a2aec05b03361f52291d26d0119002600481b30416148a2a7c0091c15148e3188e0b06971cf439d84652a9500260048d21069606cc1448e18872749a4045434b8366096c39e873b095e0d2c2318631233e289ca4a434b895e18e40d9828504b60d2c73a898511050d2e02f825b07260d2c751854f034e068474a85231b71153e257863900be096c241881d0f1e02321a5c25b095e18e402f89b284771cec39c855c836737ec12d80090a9e18ec1a5823b1b4221744018de11a3230a41b1916910be19fc69f860d036634dc3228d311a3612f469a4d1ba20a346c971846b1a5d346e1b18d1b1a820fcc1f4865505ea34f46d482e1091e30f268dc73b0e7250f2322c73900d612ac90f880f248a35020d9c54f00120d2c11d825b0c76368442e88031bc23464614916910be21ec3228d41240a34746e38d3100d64b546988075036619fc69f86fb0c1a0d8c1f087392462346c8528dc9101e1c645418afd02521c226e4d17d1a69371e2a684f51b530fcc1f4873905ea34f41708c570e323112614c23d244e0b846148d308c8b19141b1838523da3472322c73b0e72191443a8d31249634f26d0c34b001208ec2a7863b04b619e4335860d0cfe34fa613cd35097a34da33cc6e71a69157632c854b0e510d2e2a7834b0cf212bc02e855c8cf30d2c401885d0fa244142a7863b0476096c39d8c270cf2363e9718c5d090a13049944c278cfe309a658c60f097648ca62ecc5d09824cfa62ecead0caa4aec7694c27a91a309c26084bb1d21309e31d866d28961b9c748434b80ba153c12d834b098212bc3b9cde1241a3b4c75684f51b290d2e11d873b0cf2153c1a58773184e017412d854f069621749068de11d3e363c27a847f1d19309e2a7834b0ee6261642f910528951dcea46825b267519fe39d8678869701742a7863b04760a4c12d920d0cfe3b4c3738773069a0d2c77c8dc70c1a00b4421c66d25224fd23b9c05d241a37846d0863108c618ec95083630e7a0fd42c6873904161dcc77e86ff1d7621fc8d1808d1ae224b47798e8f10ba45a4407815b1bd601d4421487f8f0e45a4922880e8ee701749068de11b424b8c39d8713240a197c6f58079108635c48d1878d10ca186c3b9484380ba24b40588ef322563a3c08f88651b8e1e3401680888cff153c6f092e304b618ec02e92a104761cec3298843234e468c43f89850cfe186c6138c5d125a54546ba4c5d8e76545477a4c27869a3bd42738d74930b153c12d823b00ba4ac4421487f80ba468c1b18da71dae35e43738089011a00b40c98dcb069624b480d8e8f10ba45a4407853102b637bc03a912c90874b8c32986551bc21cec6c88ec1240a377c421878d10ca186c33c8ebc908701d402e91a30112357c01680b1269236ea3b9d5151df119fe3718e8e8cf30d34a8a454f84760a4c70c453f8db24802228d2e30caa3bb415b805d24021b7c76642e78e761ce4394872b0a620d8c658423b98ba38643b98dff07c216341f483ef0b22082c3128cab047619dc32686790c960e34173853f0aaa20c4228857514c6329c1d08cbe8a7f20c439c8ca719de339438c8f0285cf0fbc1f4838d0416189465582e70a7e3b02173c4a910623b6211dc20b0c4a32ac3b98dff0476002439e873b07d20fbc97186070cfe3a3472a80310a9e0b9c43f838d10863b0243fc73b0e7237222a7c25b0e761ce443f87290e56153c0bb8da91d6121fe72a805d1d82505c8d6467f984e128c6eb867f07de0fa41c68843130a20c4738467f84b639bc4d7867f10fe3e7c77e4dd7984e128c12d873b0e721ca439585310a9e05dc1b18cb11cba36a60d388d099634b344074c2784b61cec39c8e510c8e309c75387290e5614c42a7836305ce489c90a944c984f32c4728477398ba37fc11d8009041634e43128c2725c61dca613cd2907e60fa41f7864d0c960e346a082f5184e34f23b9ccab1a6234a439e873b0e72181c6d48d410ee60b9c6e4c54f0e511dce323806b04b61cec39c87290ee61caa6d4cd2919630fa41f7871306d60e344c84cab8e7a1cec23294de98bb002433082a0985313d469e4a27895e017c95849b3a3824a8a42ac02b005a351a36ad2e30c62118c39e83f50b1a082c37f865510aa3bf436a901a90ab4b8c32a846913663bcc733860b00ba21bc261884f0a42147c6e388551df126ce36a86db1d9d) (ReplayFast.packedGroup 6 0x52f46e7805307c20fbc1a4800709aa147c290835b037202a403681b381b2044a003c84f25c6001c32c8dc8800f213c9718009036616342c8834d000e2eec5d8848f0aa9001e42780070a9e4b8c2288da31105191620690df290911462a78007109e196c971434d8a9e001c42792e30c8a196c22886450a9e001c427863104160d341a588828cb7195c44146458012213c0d984731761153e1a4884f0c6200242c884591b79114622880070db61acc33083490012213c6e7805308c606cc1f983ef0b22082c26580731bae02a49d794591f3244540918baf035e09fc6ff44518d66555a1a6cebb1dfa14dc77140078692213c00384d71c31001e1a4867f1b52213c9718009297a373c02981b307d20fbc22880071d6e3ad473b86ad0c9619343288ebb1d820e3472a86df06d63292003c58d000e051c1a6400786660f842c683ef0b220d6c28f854f0c9a1a242aa86ad126e3a046e180071dbd153e73f8dc11dba153c730865b000e3bc22a7c265248e3e7c77886531dd9114642783490cfe002431880530b1a164422c84970a5606e41a6d17701510d2642786310012197c2a7849706920d34228884f25c618cc0d98eb51b76192c328802d1d76368472a434d8692002442786310a9e125ca5e834d0cbe4b8c3198dcf056e118c0d9873d0e76191475e8dbb0c1a00b414086e71086317472a886110ca467c3ef878d1d760c5ca12808505b236446ef838127a91916105884f0c620d2c6fd884f25c61b9c00494bd0692082c318834b05021634231873d07ea1bfc2a7834d0cbe36a431981b300ba369c044878d10ca363a1a4c009109e197c6e782b725c618c40d9820b1a6219141a586551a7234a43738d3d04d20d248c7454f8cbe213c971863108c6002439e83f50b1a0fa41f7820b0cf234c4695864506961bfc32a8d391a520e346a0836b0a9d19e632f884f25c619e432e8e0a8cf3197c004884f1b9e0adc971867908a23ad473b8e550c9609f402e87ed1d7519e632f8da9109e4b8c31981b3001219849fe86790ade1b546af8e771caa00ac3738c6100ba22541708ec10ca63aea36ac661109e4b8c31980091b9e0adc318805308c606cc39e83f50b1a082c37f86550dce215436a8e851b42393236ac4630daa399ca4a918f10ca0b8c3c68d89011a523c0c981a1034e37546d98e5d0a9a221a36ac05d112a480477e46798012213c6e782b725c63adc7408e630caa1b5402e92011de5197e23e873d109e118c39d86311366213c971865f102e19e436f8d390c9634f240bc65f1b5206cc00486e70dbe205c7798e671b8e15bc7658dda902f213c97181b30012192c7748e610ade3b2c6b546758b7e1d7a32fc1b3109e4b8c32f887f1b5218cc00486750c96194c7748e610ade099c42a91828ceb017c42792e30c6606cc33a8e67090651b440b46759b52213c31880091b9e06cc39e873b0416099c7cf8ef31dda19d43568bae90ff11f45c08d388cbf06cc69f865f1a5234f41348f9e8cbf198423e884f25c6197c6d4800903661ce402f82811af221fc044802b1bb615bc4c2487f8f0e50b443f4ddb9f3e35c26bccda90012398c733856f2506354a69fc6611b52213c97180090366194c69f805f050235e4731856f10aa4c926bcc84f00be4b8c3298da91b4e017c0d98d7927e9369e330884f0c6206cc004802d10aa15bc80d8dc3112a125c7404d798366469a42ac84f0c6206cc004802b10aa125c6bc4d3f909e4b8c3298009297a06cc6948d4104d201ac44a8d2b069a34fc3b6861a9aff36246bf83711b4d375e004884f1b9703646e74dc98ca6555a6bccd6b1aa635e4aaf8d569b8f099c733453f80ba099c29f4dbd892e14aa6dcc3f307c24dfa6d4c697109e00249278dce9b471974aab484384de18ec37388429b430b846304d2f8b1a45da68ec073099e433405491ff03720e3a68dc1b901512c1e930910510be2c1a68cc2e1113d0d2616c82e1069234a2630c26700ba4be49fa4c2984d237ea5c4c06525392e063259556944f1bbcaab46758cea2f1a4d9d19f2aad24de39c8ee92072406a33ac675126d26167cf8ef2926f24dc3034007834a14dc0038834910737ec1368dfe90ef067c87b46658e761ce432d83830e55125e027930c8367199424d80090b1a06cc6e792e30c961a2435688768367125c0d98e0b10f734842518e04909f0024275856f09d1199670c81b3092e182e8be8d35095e3ab224bc49700da16340d984f8892f01140d9849b001202a430584630be217e4118849b07c20fbc24b8c61110647f475a8e99093a3b32305c49b0012011405483e107de213c332860b2979213e004849b008a213c00e80a903660f841f7820b092e4a040dc84eb27624cdc115484f8012011424d83ef0b22082c01384850ccb126c00481b307e60f8424b8dcf27021a2433186651d5a12ac7664665897a129475a46639d62368c76e4497892e198c758849d1d91198e258849f1d59125e7468e91094a3a52242d1ff2502048a0d9c1b31c0a126c0d98485092e19fc004804500e602a4232847d0e7a0fcc1fa83e10b1a0fa41f785910416373c31894bd25c60d2c37f8655028e4e04879860b0a5611646f284bd0dce213c72e826905c22e22305c51f110512160d98645090a3a64228c645041618c41a58e610012373c1338450890b06cc26084c3090a))) (q (q (ReplayFast.packedGroup 6 0x154e12d93032062217400085529b13183c01e82752061237e23188df09d126c6071937a91fb03ec6c448df911626c408486ad0d2e213c3598ddb11fa23e447088df0b2e102c74fd0ed279d26c6445859902121bac376884f0d66119423187ed13ba246c217939f0ac24c648a489b082130424706c9d10e72383274cc0e31d1f02d40884e898d0634fa2e2c41126dd136e47684090b321712084c5f90bfe1b4426d86b3021117162e281de821304242b0846508c603fc27c84eb0b5a035c4e189d7122a23cc2178599273d3a0600382ce9cff028c08a4e7788ca118c839907f09424252738c75f26d139be20482c103bd39ae4ee87ed11f9042623285bb0211395635884e89c9b104c22744db811e26bc2fc85f108ca118c26e84db014a1a0a69fc46508c6137a4d2d571216a504a473c8e7134934ae695846508c63fbc69f8ff8917b058c45e4de38832378a70ac4630dd613a2706c5b928d1375e2208dd69bdf452c2244ded858a4a2a4e8c8f30fda2742473c7ed11cd0e1621e85bd03f635241c284569bd710ac79c484f88ca16e44274de991a215944dd4de5800e462a6f1c0d521c1377e14a86869bb7118c06b84ea9baf1b0c17c4dd5875a3d822afc5b50abd37062078dc09b93128c78c4dc78776115a6e1d0dd03b9370619383ad06b536ce20093769b53087c1ae4da3a202172a6d0c42d273d23ae45588eb02b2237a6c8cf2104c23f722e1d1470b8524de2328463126d363e14a8230994b1ed43584873886a4cba3cfc43322f51b56439879f01d5087630b9456811f023c10e8465093e12c47fc421d88ca118c0478fef094a3fb2047c6d508ca118c6d1825b1b663644147808f20a2329483686d31b221bbc3788d8f24fa41da047c4631b66364424d85f90be21a046d9849d011e421c36a8da308c63644147905300d60a546d4803d0c3a0a5c6e0825b0c061bac6c7920d0fa2449c984821d21160ccca5d408f9b661b546d184631b220a3c24e905300d60a5c6e082951b52096c24d85f90c0636843e18803241a489c047908906c6423462e86c10e55370682d849d20b9368615f80de994b3684652900e9b4336cc2318da09b6711947fd4da388ca3fec24d85f90be21a1c6d14da988ca118c92e8fbc9b4f10449394da388c636426d0c4a11fe136466c8906f094242126c8c4a7093a41d26c7d089093a41e236ac6d508ca118c6c78f2d1e66127479a4d8f88ca118c6c784a9096a41aa6c7c46508c641bc251907c9b1310fc85d4d798b5a50526a0c5ad0b2934fe25090069a5711942318d2b1fda129c7f94d2b893a12cc7fe4ca5893631762fc85f10d011b5636a846508c6317479484a51e553176258849f1e611b5625c86d490ab2154a134bbb864e10549da4b818b4e10840f849b3876254fa4c2c20704121dd249bc0a309b9225623284632831222e23285bb01fa13e243fc40f08a92186211844890ab43c4a42484f8d8213da41ac703102f049490847ed88c6500427586970f8b02d437fd2e529091b562328463097e12b4834467f8c2e1f12121c83f0966090a1bec37d256d197e038927e8cb7016426080888a5b016c296454f80be00bc8c945378c2219b2296c02f033609dc045435180ba468c4048350890b102c34e85970e8111462098da486a3185423743478a9e403c80284a71ff5080e1018f870a764002101c5390a6e3e320d8c0a30216197c0d88485251a0d4410184511f7e372c22c852e8407064c10181b1090a4a340d780a306a2042c2ad865f00820d1c7c38f9d20010d1e1a3883500d201947a4434780e23e3471390150a722eb413a8346890b06c432f81bf00e208340858041018e009c0b4888104a2195c9e941b18cbe028c085804103621b521a3c52d01d9080e32f80a3021601041a3867f0cb606c40dc8575090a01fc0558ff9200e11741018f751f123f8c01c9159023201a48b7465b8fda196c0df467f868e028c08580410cfe47fc32dd1210cb519fe1a382030cbe028c0c9810b008219fc37f81b90aea121403f80ab018a3ff422e849d102e01a47f28f77067200e408c918c902f084c7b68fa51f4e09c419c851f09ce0d7483d8fae8dff0d1c32f80a30216205a33fc10b068e197c05184a7096619fc37f8817837e1fb6946865b8cb60d461a892628dff15d428f807f1fd919fe32f80a300e2083408580410cfe1b56063848580e20834013850d090a40d41f183eb065a0be4128467f818e43942954351a99201fa1a3c65f014601c4106810b00820d1c33f83191b96205c3f6862f0daa14ba1a3c6ff0cbe028c0208fbd1b96213c8ff81af0a5e4b441a3835101b2518a427c0a31b9601c410680410fda18bc297857500fe3fe42508fee8dff401c32f810b0cfe1bfc6e588178082028c8ff80710632001c32f810b0a5e18bc8c586570cba13ea37fc65f00e2083402087ed0c6218bc29781b90dfd1fb611782312a9e4ec237fc041021601c432f8319014606fc36ac57500fe14b600384fb25b2195c8c5932d0c5e14b233fc07101da15d48209263299205dc91a81be8cf3199c5b2465f80e2083406391148cb711442a7c54f200e12ac7fc454f897a12947fe448f84ea09c47f244519ff63d44802847d201e1144253920f171111468078ffb069b184413a8e648693191c254888a80132f04683866719d1001e707884f0012) (ReplayFast.packedGroup 6 0x1644020889502164724179865d00fe0a2c94682d7110234742ac48958e720364a72487b80e634ba422c4e91c0a2114427c0071bed211671884b30dce33ac37384b30dda388431a8d888e67130401788428ccb0a2c17946419dae199472c4371802a38c439e873b06e20834328828d0c0e36fc455453f8582353a1b8ce310e7a0fcc1f4873910f60dc432784f50dde0bcc36843718c9e0dc491e8dbf09d10dc61b8800707e60f842c683e90e720a5c42282f5059e14fc69e8ee31da63bcc42784bf0dca253c44a8c008a7f001c39986411c7a397469b853f1dbd1cce0038fbd1cb23b3c15f82e10db21cca320c0070dbe19046948d251a760b8415f873397b224fc44a464184b6001c25f87331cc6390c170864100ba4be4a0e47338e6632ac455c62309d11cce003894f12c60afc1708e3486e30fcc1f4823b05ea0fbc1f491f5072a37ec39983711c551cce8fa8dd086e338841b88732912b19ec655453f857e14fa43dce311116289c14b825b1c161cf42c6873909ee489432586230da221ec16c84711bf5222e5138688909f001c72382bf1de5211637885d10ebd20a61708bd886d70dac631481d874a269218cc2ad1aa210e41fb8d8d005201d434b8319059d1c7600a8439055a0c9c17790cb03a60fc4a5b80272a5a534a31fc437292518861f583dd06ad180e0298dcf258e46222fcc275057a506a2f8c7390ec1177600a80c71849170e00a80cf2591030e00a8e8b004e030c0a84577941a2e5c1d28ba88aa7005431594488633005418c8922804b496c0019182804300448f84015804a222c48a89bb0aa626444e18021002a26bc2b188f92a0616646bb88f28abf0e5ca674553802a160449b454981f607e2010c021133d136e6f8884888cf03ec21f911288cb0fec1d2844888c710fc9af437faa060b8c9cf41098a02170c72b408f8b6e23f200ac015135e00544c8808f0b060096084955280370ffc43040159322008400a801b1c1a1d9a00dc021002a213c3b140159386006c00a8109276637a437b84d92025006e00a80a5021217e42f886832042405c4e486db201900564c8837f004a1ce4427801b1fd600542a4401b909e2c0200ac5f90be2006c00a825b0d063f547bf918b1a86347a012c025004226444e1837f093617e4301872909b614c42a9857700420424232846320423fdc8018f210c7e00c402f944d103a1e3c04380890752267a012c46508c617747fb90031e4218841bf89910936119c012849b08ca118c2af84de8c4300c402f86d3105240322eec37f1322126c233802509b6154c01089c30aef07d43b344db804211942318fdf1fc23c447f5803100be1d9c36988291fc500961b1810908ca009400d84630e8640dc21e87550b6a062497f84db0aa63f7c7f08f111f0a211438e88150bba54aa2a9c02111a2267c1d2897489b7009400d818911563e32233c02113220dfc08480250036154c8138f1f1fd2136c3b39037030e3e34233819b118e22f445844db893617e400d88951102136a2afc021021217e42f8846508c61d9c34190211fee400c790825b1a55119e23284670abd154e084846509ee4ecc2dc855286ff0084084837f079215dc3108d7903ea270a310c109276600841bf83c9078e15dc231846511161b4c1938397021217e4012801b0c0606246bc884f11da03fc4e1872904aa3b1c7fb9003201a3e3c1ca8f0711ce543475288eb08360caa2bbc37f0bf217c4744437f9116096c1bf854989360424232846320423fdc8018d2b1e410dfe310889500420424012801b18ba49240c3818906fe15dc2a4945498bb31741468d3e98bb11947838d3f04b6126c084846508c60a4c62e8fcf1e1e3f447ec8d2b8062519262ec10908ca31746958f151f3e3c6a695c10908ca00bca0e8787100648bc9068ffe98bb04242328fc51f3e3eea580c0210ed1277621789d19ade15949fc402180421ed44e848e1886223824dac3ad226525662d08e56923710b4750490f886643ca47cc0e311db042423284fa91c30eb497f48d7885e35ba455c8d1122a05644dd48279b223f2a3f6d02904e209d412e904c8bff03fc17b402188ca118c47080210146160426e44db88ca118c78f90011fea52447ed402192b2118c27580b50bfe238424d899113860424232802500360054231802109ee13ec2ce90ff021603fc3f684dd1e2e3fbc7fc85610062136ca3d8895257a3f4a3f6c465021213ec07193b3004a006c953818908c613a427b85b9016a126c4c889c321fe042c28184df104e45a43f688ab136a243c4768e4f0b322c02455c49b08ca1bc448a8f8f200639ac4228e4a8fdb22ac3f688d68bff1b4c2ff85f108c63952470c9af11c2317469548e1a802376c4d7808f0ac226444e1884f021217e400d88e113ba23e444585990d2a246c071954091c3376c34b89911386165c47088990ff626bc014808f0ac23ac486a859d0b8d23863a09485081623823bec77d0e811a8630a86a09d83028c08b4eb182125562740c007057e3ef24ebc3f31d0126460848d788aa726444eb8719137504262a989c30212500437691e09cef09cc12e82751e49385637784549bd3158449b8de89bab103c6ea4da388224dc4a7048df9b4606022a9c8df02121b4c23284631c2a13a427586ed20e641fc84a8e770c72183c6c48fbd0aa615ba753c2bf08d9)) (q (ReplayFast.packedGroup 6 0x18241a586ed09d10d2e13a834a8c1309d439e873928560d2a2b5c27507c20fa439c8e790dce0d2c36287328697182474242cf8a0a121c00281b1041a0d2c30d82cf00fe15ac71846098c6a40f22b5c03d04f214c4304873922d62034882883910be15ac33885bf0da61d7a167c00707e60f847518627100e0afc1678c028c37001c1f083ef0e060cec1ac8c76890f141477f80050a0a06c42438703000e0fbc1f08359041a18dc71e86530c820d2c3148edf0c3618b2320c6610cc518de25584bd1d5a12f42438703000e0fbc1f08359041a0d2c31486371f7a190430d8be68c5b0afc5f34487841a121c73d88131d0e12dc1a5862d1ce9121e10686d1095612f425b87dd090e3b54403834b1d59201e31686271d351f7625e84ab041a1f7400a873d0e76362c75e8ebb0c5a467a243c6d10956001c31a88071b163af471d852504f236ec243912922b1201e36884bd041a1f761a58ed50c5a3bfa368cee51dfe0834330862d0696198a0d8c5050da206c42828661000a001c368829f0fb7220c5d846d18a0a3d8c1f48005000e1414330829b11060fbc36887ef07162e746e88dfb06d237fa368c005000e0f841f7835717221b4419e47738732530a399c44f22b61d92368c73b0b221c4431685288c83194c25e86408ca739ec19d8ee486e30dc46ff453f834e223a282ce190a0a14fa320ce7906763b5229fce31000a14fc2f8c6230c3e13a229fc015000e1cf439d853f1956181c32885f105321a222f8c677111514fe2fd956c8a0b3864718800507d20f8422785f10e721d8c51391e525950dc619d8e22867b001c1b88e371c920cf46d74371a2f20cec19f8db4862b187c18a436180e20a3c940435f8ca20a3c9c743158de21ac216bc5250c5a0d5c388424186c220244d3423d80ba50720f5c6531c4106c661384c109863b2205fc28b1a3500161b88e310e7a1cec2c683e90b220b5c30d81eb008e06c434b862909ce1ac436986ed0482001414580710cbe02a40dc85d10a561c448738730800b001c1f983e10b1a0fa41f7859105ea00146b58d4f1aa6358c6b882e1097a359428f852106be35d46a3833f184500161f983e905ea001c2828df70d9200d415e80bf1cc20b849008317000a51e43ee40bf872e37eca2787c70fbe1e543e188030c6a0af401a82e1241a2f7411e8315000a107432280be8a0b001c7768e471cce09d4308932684830dc416b81b109ce38c439e861b0c521ac4376823b909e388470c8e171a9506c600a82d703d6011c1b88733048208ec14580a9036213ba120c58d07d2356211dc23b06e20b5c427861b07e60fa439c850505b20bd417986b301c613d43b98637057e3ba475b8e630c221b9c120450586e20b5c0f5884f0d9208ec30d873d0e7214fc282956b0c821acc32a86110da21b4c3ed82bf1b3e4bcc73147db8c221ce46038b19279e22943df948b25e637ea29fc23b05ae07ac30d858d0e7213dc27c86b301c6042c29f8773980e4dec58c473390f607aa364c27504ba398211dc1eb0b1a4594718837105ae07ac11d858d0ab3141427c423b808e1cec1f0858d0e72164411d92af015206e42e885052ad64c042ac88751e9a1cc211dc84f0c360fcc1f4825b051608ec7668ee91cc20afc372864109ea1bcc77682f5105119067668ee90dca185c15f8e611b3a0b7c03183170fba1f6c89387992472086a11dc28b1bf6213c145861b07e60fa41f7850505e655ac980864117b60b7c6ca84bd1b3208ec2a683951afe2fc2320c2bf1c39141608584ee83d70b5c1b88e31000e07ac32086c90e663ef496f8e410a0a3492399c7330c1609d43b9885f10ba449c8b48841000200bc94e8d308ee709d43b98ecf1d5a1b8c31c85368ee709d499447339d9a3ba469c8eb50c2e09cc2a7c4a90a9d1b2630d873d0c521ac437695568c83186c003873d0c8218a427386b10da61bb43648fbd1c82349471d8d4f1c8e0a0494146c9857a35ac68b8e131abd190600386370c821b247218ee91d6e1b9c70946c98c82001c15f86e51c82141671d805f1f2d07ae16b83711c62001c36485050c8207ac72082bf1dd119060038d25057e34ea0f5ce3106e20b5c36485050c6e130414086e703d618de7408ece8a0b1b2423e80070a0a19047de8ecf1a6a09d4308802f0dc618dc42046418a0a1b2430d8d210dce130460091910de5141636480071c823b347748d390dca185c139802f04361f1c3ef88250636111428285bf0e6114fe00386410a7e390a320c2bf057a35b231bc7c3224e200c42f87330c8218dc335473380ba1dca364c61b000e1cf439d862909ce1ac436986ed0d920a7440387331f7a358c7698e5905c217e2399c3f307d20bd442282690e6521160038d291c6a399caa88d528e67001c31d88450e6634947238d4f09820b840158c608e67184415e87331a2d21165ba8b7109820b8469e4807800e390469c8d6b1dda398473b82bd230d186e00383f307c20b3427389d685af0dc470c84e91c62001c4228fbd1d2209d416b8ed30c6a1b746c480071f7a09d416b8ed30dba18d474884bb1a6a186ca278d63021655aa30dc0071f7a1874a0642d79d22001c7de873d0e721bb416b8d350976225415b94e529360b6476a9331100e4414401885f113e186a44ac4bb000e11b47de461b8c36190216bc4eb10f60fcc2c683e907de) (q (ReplayFast.packedGroup 6 0x25dc34b88cd11ea1a744e386f90bf617cc14b86872476136429749c9929e25744e18413081e25dc2fd85f3041a181410581b9077e1c4449a852f2476459a4e1c957099a083c10883f704160afc6f949778026008c0da815092bb255c4a7844f0826103c266820d041e082c4eb87ed08ae25dc37782f513860bfc4ae49c3841608343f6825b0bf617cc34380a3139223ba4bbc20b041a1fb412d85fb0be61a0a47ac20b12ee270c47a49d7899a103c209893511de25cc4cf89c98026008c0a8820b138623324c9c9930d3a26224a7c4cd129e27224e1c129138527261058957057e3f2a4e1c2bf1edd253e266820f0422270c1fb820b129e37ca4e1c44d1386082c10692b493871134a9a8934928b03ec17944cd8052438c20784cd12e617ec12d85f3041608348b38683041e255c10a8fc30dd60bfc17a8968899b133449a840f13861804106820f0c0a082ca738457128a52ec18a810b1fce3f0c7eb901905e63d4c19d82df12b9270e209840f0026008c22691af12e617cc302871104163c72266c413081e17cc106801300461814105893505320a7426691af0e2223bc22288cd12e618042f9820d04163c140948f711ef2017435886eb0da6494c7bd44cd841a082c26649458c02115c18a860504163d0c7f38fc305f252ec4a2833b203126ee107821108225534aa383f6935f083400c802304220624a2f818c92c73f2c7f5833912c526ae1cc8990934f083410892d6933f0284a9a499186ee53124bac7b3216e1df24b7c421084624724b1c33b242122fe20294ec916f22dc1ce8399117d22de45b83a112dd253e15f8956926f17ec106860504220e2c1c8843d0e51245619c9159034a44c21a3c3471355241e464869d11a50be616082bd1f85032621c82ad05f2073420c83f7065a0cbc2a980c901b6009a04ec09d04420a6247cc6c30ea923ce12291328c370be430d82f28c170c9c38e873b000e275c305835891db16cc24484f891d7520c0f848e7864e4efa468c5b10ba9231e0ac856527e522f607e9154916315942e3488981de00520f3c41303ce222485248ab8b76227e85d940b0c512256391871f05cd223e2b28d66911716140f94889906e204c6ee47ad874a1eb2443c4892acd154e156855291070ab4889855385e643842a982cc8dab1b5435c487b87fe370c00d4875a1664282437c5b50e99219e211884f87f653ca3d6c4210f5a07c2422c7b3216e509c869873e9083108c6aa4241896a0902418c2c305920fda3eac267241909be307805d04de4cf43ea4829806212d402e8868902702c40248014901b42ec1ec81e69013528c1ae434b832a0d2a403cde123364d2a348c6910caa0b9a3eed4271ae6260a399c5a90e651f6e3d888910ef91e762cd832b29b219123bec98329b25212399c42f21662274a45874701c61acc94a473182d205cc2ee4015802a42f2228c01508a105ee00a817a8ddb005484046d1802a4bb2363c01523991af600a95288d4b00546544137802a04da351c01528e119ce00a92988cd300543634663802a1af2080c0150201194e00a92288c8300543394637802a3e82316c01522c518a600a8da48c4f0054552461b802a5122305c015120d182600a86a48c0f005488a454b802a1a8a291c015222d141600a93b089ff00547544487802a19a21f7c015110d0dc600a91b086d700548cf42e7802a181a013c015004d0b5e03984cb237a126214fc60d21064a8a14dc04f23dd08ee373852283d701146c741b1a92e4ce2002c1eb047606c42828005000e0f841f483ef1bf637dc6ff84871c1e13042598d211c0a147c866835906e20e341b58e2a83d708ec0d885050cc20014003829b05ae0a7c44180071c1e37ec6fb8dff1b061844031886f1c56433470584ff03d60b9a14dc0050a0a08ec4418661000e0a6c14f8bb0867b165c2d0877c85370014282823b110606c433080070e760f841f7806d05364a041ab8b91067a147c388862709d10b5e00285050fb608ee2a5861b00e2152c3048e31000a14140d882d707d20fbc11d856b04b6182c0038e0b1bee38847078dd10c2201a4433460b8b1a38c4002850503620b5c27c810b1c621ce439e86092856156637684ee84770b5c39e858d0e7208eca1586ed0ab108ee16b823b04b6182c31486dd0ce2217c42791270216385c6ab91591a8e20442908d5a8c53001c75d8e470c22475c42f9127289e042c6b8460b9c421b743388e0b10ba45a44448d82847719848ff80410475152e71880050a0a152c0d846099c62001428281b105ae182430586090c3714143308005000e0a8c9fe8bb08c1338c400281b10a0a20c436982d707c20fa422787310b7e0b640038e0b1bee383c2fc8b9f1a96042c6c1454b85ae121e70584a71c1d06de00a92b3008e06da16bc2d7002a1974330820d090e1cec3518830890f1bcc41842d787de01fc2a583e90cba3d3c1c7910d0d8a20c20d8c1b1000a001c39d83e107de0b5c00284868ad71e741c78250890f121c00383ef07c20d6463b83711bed0d2e017805b011506c62438505000a001c0d88e3d1cf63a5413c834b10be4ca4764434b800e38f401e910522be3b220d8c4870a0a00140d8884f1c0a37fc7058279059f18448eb885f220a3f1a0d8c84f0362121c28280051c621cf439c82cf1cea15ac1a586d30dba50ac742434b9cea) (ReplayFast.packedGroup 6 0x171a1acc0d9268104164ab81050822083c10582cd01c22734107820b08220b3405a954d0d2e1bfc477410592ae082c08280d905a104161ac895713361a5c356820b041e265c4c988ef07f210544b98105083e0c2418289cb0b36242ca76891d11910416105820f132e0414477896712d6259418894851216249444c895f0f0622d41db894888db0e5c7af435986b2266c16c8957041a083c105890f126e10443cf8db9000a0b3424d84e709ea1b24106820b0aa211c471a846d1ca1154671d846d1d190d664ab83590aa120d692187fe8aa3083c105899711de082c107899707fe154441a889328261ff43ff880121661ecc1bb87fb11a6241c2cc85a32142428c0cc85c6912722e447f83ff0416083c45c8917132226ec481483587fe22e4105831111f62434471891712de0ddc99045519172154449a88fb075222b22a8c397041e22e4222820d0032008c1089535014a001441a84cd1aa2269c8e780e9031214242a88594906b0e5c1088415063220d21acc957041a082c46d88b911ea0d64471896f11660e5c4cf893911fe224c49d88f329d62512459c3ff0416083c4cb84490ffe0ddc45948f58416083c4cb88ee905f11041fb43599172236c106820f06b223d421c882e91eb23d41cb899891eb23d41ff820b041e265c459c9390142241c49f891686b30ffc105820f132e22e446d820d06ee264c1ac87bb0ffe0f6420a82f312e6038c485891d116623d44bb48b39172083410888b3133e473c47f893102a6546a459c397282622ca48ec93313120edc2fd85f3041a082c8db893292170ffc4d548db841e082c4cb88db07fe23ba46dc20b041e265c45c831111f6236c48688e3122e0d644b7891d06ee242c45087ff0b424ee448084490e26240c1cb89a691f7082c1078997276e26c4105897d11f6504c3ff837713b1265e20c927092fb0834105839f04ca09c41d189971c6a38cc177897c93630c44106820b136225b41ec8439072e0e7c13282712a9a1fb44c486f1206525b64b694129363083410782f505e61acc4d849bb887254624d7cd972915264e107820b130f0364166497f806a457410d4977920654944c3497184ba09d482c49498bf617cca739535014a1a02471c20d041e238a49bc433137524a6082899a92431ad48e54907820a2712471c44111c51b26208825b041a243c219954d137617043644901881a0e7c22448a98ac6359a41ac8cd07422632082d1e502090d669c48105906a273408288ef06b21d5c45448f386ee1eea454c5fb0c0a443c9f0928a86b30d6445448b38bf617cc106820b062223fc1db91b691531e74210841d122242fc4c64359872e26dc4e3830f12ae0d644b994c707321eec4c690bf126e24440a98b80912724a44908359882a0d6241ac8ef020a273441a897f138e0c249b18968906b20d44bb88cd0b36083c10589b7122225a4ab88deb0f7625cc3d98983016a0c0486c8956906b008c00c8189088a20d44498397126e1332449c59b07fe24444668421134a53b44b84835841e082c44994271306049405a88a90e06430c44d8785106a43644594835804600640c4820d072e2e6c1ac8415106a36cc4c64893804600640c48445041a1edc44d948511e60e5c5cd8359082a224a479c7b71136521434b820f041642a445948a984160d74454839711670ffc41a89b7134a2434187890091530844105926e906b22cc18788c88bd30ebc47943598422082c100c359106a0d5a082c8ef07fe17ec10086050e52264c4e98423115227344db85a5020a17a44668867003619144a487fd0c2622743a393b90d1a1c5c38a902c8bd316944e6859b1152108c1ff8201217e2444a0988eb0c8a252443d832b0ffa054c0b086132166227448381f31b264f3c4b980ad0e2e1c5434685e8820b27341068211072e0e441c68153135e0f6421d8105122225cca8081f0820b08441058104932723bc4e989bf00361ff444e8992937f26341d08397119a26341cf8999933e24d24c9c9b71b0e26324bfc7571a5925de2d793e492db1ff4859889d1289241e106821104160ec4a0883d90209224e44989930742241a18ac20b1f6e0afc30094e71fd60c547f3495d8582257247ac41d083e23d445c895e92c3082c06b895d857e3d024a9c2bd1cd1253e2d1914c929b165c9b94949a18e11224a2d48b29424f3a49fc5a30b32112419587fd016a42cc0f980e3022123d6210841d1205238e36182f491730834107843f128922de2d08746916b22d40c088e2899b22dc2664893929a22cc1d08948899b25b44bf83a511710fa61f4893f12c20c3c4b343e987d22534184895287d30c041818998829b13341f48433029a0ee44b4895705fe24d20a6c20b099a0f641f4821106ae04941ac8703029a273490888ee8b230a9c44943e9899a255c21a843708622734488898d07d2274a2c6c5150b290fa62058433039225cc4b482a70e6a106c1f483e7063e1fe44538d87237a26da266c9cd099a23d42f986050e22255c39c858d137e00142c8840b13a6253c34b915109ce149c2b0833c929f133476880048b1b1334002858d23b123d685688f50bf617cc34184cd126a255c1f0820d041e0bfc4b48e1505e923d64a788f50999253e1dc94e691eb24d4364c20d041630a43648e40899b17cc30284cd129e25744ab89c3081e104c22689c90e22)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6840ca8fe91f1a00947ed8de10fae1e3432d900a804b0e04142910300f60944440900105b218cc2578024867f0a0419f849b0476402a19fc28126961e1c8b488071fb6389c71581a3062f400446d900a834746f403f406b9efa389c715806b1eaa068c80088051e3e00b418b8fdb0016099c7e48053094a01f47c6819502323a4c0428fe90f120a4c3d192a529a10c5e7158e270f51068e0358f5500ca188c7be833f0c96068c1a483171fb6002c6ef8fc8862f188c18b434980d604520d1c47d1c4e126c26b84d31e3e4044016947b03463f6c04387890f0e449c8b4848309021764101807b228223ec7f48fc904e24b8219fc06b0fb10c5e14792f483b312a48c1406b9efa01ac03a806d00f201dc7c68f1f20023f6c0058fc9005a04640ca8057001e099c757901103b23fa414992fb29a2192c199901f025e4bf490641d98692402a035c6231efa389c18b8fc911f63f6c19f901109a601ac14a82931e3e3fa401681d91d3a407c912902680d70c5c7e48053067e40442698e2711f638ac2529001252e153c8058fdb0a8a407c15b806a8a8b0994133854480d71b7c03592008a9f192c97d45459e3e132668d8fe8867f38ac71384a5067e4002252c4c90f350cfe18b8fc9067e3c7c71388fb1fb6099c7be81a3005a01742569222867f389c47d8fdb00a638ac14a8dc5100a135c0f59001082a402c252833f255e553c344837127010cfe7158e27100a40047f482651f3e49ac80f4317a016002c7ed8e2b249a3c7c08b8273009a139c6e9901b2002185c15f854e83b3069c0d090110a423df2031c5152511002e7138e2b001640040ec8f1f100a405480586e700c63d5427a901f05c2042c2fc8f4480c7076478f8e2b0016400471380631fea201480a900b0dce097416f8de10bf21f4c7a287df09ce0c5c18dc2bf2035018e80580631eaa076478f825d06363a5c49d431b80c63d54005900103b23c7c7138e2b096612c480a90112596151494440df89ea407a031c1d91e3e0c6c7a2804100c60b7c005900100e60974805886d202a193c268833f0b26037c3e187c70f321f7c075831701561b4c372901b020a187c98586910e02009a2c9c00b2002076478f84d10c9e0afca1d901a867f002c80081d91e3e1344039864f01c61a5218dc61d04ba0b6e15e80ad12fd07660ec8ff50c3a0974414900a83b30174005900104ba076480a82db241a378480f82dd89ea3d5216dc02f0fa2449c11fd44f043a08f67a284e720350766017805d04ba076411e8f5505be4c5c3c48787224e200c10e823f2036176427392e71e8908f6005900109ea08f480f41d983b2404425f900a83b3002c80084c90c9e00bc12e85211e9e3df47c68085032a1e2474e9127203e48dc10e86eb2035075e25a900a801724e40058f1f0952402a005c9390016072e7fa8047893a402a005c939093624fc323806b04ba3894714804720161294808851f0a42408c7be80390b260cfc3e187c70f92200c3ca87df10fa08fc0e592a105ba0b6c7aa810b00da3d1415e80c10176075c0ec800b2086064c05482971fd20d941d087f906361c1c44d86e50e81255e08c8197208524e64ab8f1f1272402a4abc02f28f524fe80a893f202a129c805493f8c2209748e1493984ba24e4a4090148edb1db4732493984ba4b747aa89391277042c7a2493984ba3e7c80f8e971fea135c91f80350c960874989901b20461bac985423d847a24de8cd87d492671b7431a820d098251948e3866d2002016c4328f8d0f1a204c0468f7d0326068c7b3854d202124c60d1819d1efa204c7c6492589a613647fa8f1f0c2a00c402f8868922f142c2ca47f1839a182e2da90f887570114977436b88b20a446de424d83a214141f840c98872501415682f3049a0dac06491130c160cbc3598d5101b20fc41fb841107564d8c0c187f103f224944988bcd122e2814501890d141524c654d8a9f084611c44f0939e922f166c48b8b8f172a2e4c211892b8aca4e7a48bc59b10ce38e45d389171749249e424888e924b2e645538bc5177a284448ec181122f4404447490d88461684a7a47f1a94e0eae21c9405055a0bcc126832f06d603641f883f7082235445d482ad1aa224345e693b70872501415682f3049a0dac0648d51154610e4a0282ad05e6444c305824d065e1acc6a88bcf08420d8c8e593cf260e2294a7587b10ffa1efc493892b1306509c00d948b015a04640198197075601843f8490d855a3544586473da97a13b21b5cdb90e7a10e488982ad05e61cec357836a91071a8c0ff432f88720f6c196832f0a0a220a305c4150c1523fe2da88fe83331eec85990b7108e541c37285c8813f0ffc3fe87ff21661ecc850819903b9019e033809e9063001c418481d87f6207214dc00705351576141855c921712c4930490780ba468a481c39d1dc123fe0bb920891f7001c98a48f9800e397a3eac05d0fa923d622088f891e710c44da436189b20d8232fc28b0cbd236e2538b8887e70f941f948d3800e4aaa0f5c62503d52326a058b3c813f09b404f48b588823cea3e6c23515391bb633186ec8c830834a884345800e0d1213bc2770f9908a630f822887e70fcc32048b3a37a281c0e981d1092a177401388ad88f613aa449c5b5112a1d42444c5b329511b2690d8889233915461568eea88e3165c5e643f99bde) (ReplayFast.packedGroup 6 0x4e3c19680272846389c4698fc906c240440058ff5015203c4197801520025324965401588fa127c2ad8bad18e608545ff400b802a3c7c01a9015001649347ed400b802e009401a90150a42404400a8f1f09ae00b43f782030ab63e340058fc9261e3fa413287cc805b00d480a80151e3e00ae14a8066802f005478f8e271c562014265802d202900567138e2b006a405400b8f8d002a400403e84a4802b009401a901500723f249878fe91c4e014400b8f8d11f23f6c135805d040a148480881a7041604947128e2908ba12b40298f55102600547a280ab005602343b7853f22fe1e243c385330f26200c913836706ca047405c80bb08120a9c1eb405380723f2401a90151c4e009402880171f1a23e47ed8521202212b49878fe904d6069c71f93450fad005e0128035202a148480880391f924c3c7f481a70102054c0e180172002156c101885b1fb60a2413e8a08802f009401a90150a4200e47e4930f0102054c0e190111fd2069c0288e271c5612946e98525002e3f6c811826b0bc20ccc6db87b502a100e60128051006a405471580392002374c035403984e600942909011095a017c23e802f00723e34101819d072500e60058fdb041a009401a90150a424044256805f005e014408f914100f63fa40138b8d01561e243c3878b0f26449c3cc8825201600e47aa81d901d6140c2ec8303043500e6106881326223d1201ac473005b00d40168fc8806b00d478f8063041a009429290230072014c30680511c4e38ac29081a32022400426181a70c7243dc4468a631f1a00ac09a814700f63d1401380cd1b6d00d6031802500a201c40168fc90c620a1c1188147015100b604290110072014c01285252046183419d80350f92449c43e885f005a0a7a01ac0250a4a408c19d9309043200d47a284e706350216290802480c70094290806280cf002c7e44063a02200b401c8661004a14947ed863b2046014c3068e271c564a8c033885d1f1a200c08f80631e3e01bc0d587cf2002146c6f092891ea9018e1cb8bb101020a8201cc053004a1494811860d1fd200e47e4820b00c61484148828520223c7c7ed84c300ba4cec442885d10c6219480f880310721e346f089071eaa3d1427a88131262080c2b640399fd200940058fdb0a4202141458f1f005e00e40128e271c56404406f8f8d00b60674736867f0479037e08f8e09035a01ec1c0818d0b6e474a01cc08500d60a2c01c4085810a3c7c16d805317610216012865f00d7002c7ed4053804a096c0298fe900c63f2413d82631e3e197c7ed40638c62125a029c25b004a0144141827904da3c7c7e48fdb075618c40a3823080730b6c78f402d897a402a012c063200201ac80a900b0dce129c035901500723f24029802d004a3d54036808509aa0c5c28f90230c1a018c800863901be19b218bc25b04fe132206fc0391f9218c4016808509aa00947aa806d00a63df442f885d0f46037c11880a925660ccc0c9810b1f1a3d1408c8033025d037e01680391f92018c06f9000810b11cc042423fa34a3f6a06fc28708fe3f6a042c063200201ac80a9011095600b401c8fc90c623df406f836b0109037e01c8fc900c640040359015202212ac0128f55005a01b431880531efa1464811860d01be0a44957823101523e3419981930bc5037e80a9011010b3fa413f81a5176202845314063805a00e47e48053041600947aa806b202a389c71584f509960b5c80f865d1fb60b848058063202212f4944850d0ca630f2031ce2b1c4e018a016c0251eaa01ac80a8f7d1c4e38ac78f802d010a08fc80080df0986018c80840df9e3e3f6c02e9015050202243c388031a32037a11fcf1f010a3f6c03590151efa00b4257947a810b00e47e480251eaa01ac80a8f7d010a407c7c082851fd20684140900b0477130411d408580d6405414086dd010a1e34432933520150216035901500723f247be900b050200b42609465010a02348008f8d0342440c7f44039804a3d5403590151efa00e411f834920360c5c42f9127289e139c7a24317a02a0c5c800834d20150c5e78f901504ea0b6c27a831686933c7c0058fdb202a09d401c82130dc608743e591270f1a217c16d8537069618d47c6901f1f0251747ca42db8982402a11fd015047e449c42f800b1fb609d43088e271c56402c73290010cba0b5a11fc275047d00960359015004a3f24308827505b60d2478f84cb2002402c46d920f1cc90d2616d849b004a3f24035901500b239b41a4823c862f407c31a86dd0a6d0b6e0128fc900163f6c035901504ea3df401c831705b20b8c80f82db20361b8c10e912710be120c1a48f1e89073df401c806b202a389c71591951f223fa41b184c720024d4c24191391f1a408c0cb934c898f184431c866a89073fa403590151efa131c48a9010869301ac80a80251f9209d47be8039043a1f2c3c686e300163f6c98b80851c26130c7c69001098e404216dc0251f9201ac80a82750c22139c16d8f44867f1b9c805431784ea0c5c7a284e720361b8c10e82bf26a90c5e13a861105b5009603590151efa00940168f1f062e038c1a4402581c6009478f833f06930a1c6e58112867f009478f806b202a0c5e7ed82df1bc21f4c3eb8803250a206c42e831700d640547ed82691c4e38ac16b8655203e1b742ed402580d640547be8281067e)) (q (ReplayFast.packedGroup 6 0x407a016c4592046005480a800b1fea389c71582c704ae407c31a8b07201500ae0158f1f005a00ee00a8281202900b600a9015005a010c800803b00163fd40158f1f0062005480a860f10ca1e340238f452016196c7aa84f5203e210c4998fda808f005480a800b1fea217c882883f2015010e0058ff500563c7c00a88c3202900ee0158f1f002a40540058ff5008600ec46190008087402c00a90150f1a2194994403ba0163fa40058ff500563c7c0188015202a183c32d855d1eaa3e3427a901f0c6a1b6c337824310be3d14882803b20224ce473e8f7d1fb60834409403b80563c7c00a901500163fd42a68f4f00fe17ec7ed881304de00d60d08f7c805700ac01a8bb0805700d400a9015005640040008fdb00163fd414382cf1f9100d600a9015006a00e613a8fc8806b00047ed8071002a4054005804504fe0c5c7f484590cbe14ba015c02b00023f6c03f8e271c56151a015c00b1fea00ac12d80011fb60a1c7e48015202a204442f802d867e19c2015d011004a00047ed807f00e2498ca6480a8804b005480a800b1fea01040228f4512a63f2200bc32d27b5000600a901504d20004800900b002a40540058ff50c1e1db2000c01700023d5200bc00b1fea005480a886d2015000600a90150c76002c7fa860f09ea407c44286dd000240c200ac0151fb6019c012802b002e3c7c0058ff50c4a01149629001005a404426c80351efa00e40dc845901521a1c811806d0c9600ec7aa8819203d00e600b8f1f005a404496d8f8d09b2009400a8fdb1fd20e441b48ca6806b005c78f802d20224b6c7c684d9004a00ac00a8fdb261e3fa41c8836904ca2e72016c0171e3e00ac96290011b8a082c01280151fb6002c7fa856100723df4987932b005a408c298855b0c32203c037811f102a141488280348073005c78f802b258a400401280151fb6002c7fa91a5102a44147cd403588de3d12016cfe9002a3f6c00b8f1f00564b1480086471b8a07ac20a80251c5621dc7c686fd1bf24afc76d40258056002c7fa8025202212c4805402b802e3c7c00a802b1fb5009624d80251f92189401692c3200100b600581ca804b00b47f4849b00163fd4012800b1fea00f400a8fdb04be005c78f80730c9e47d494091fd1f1a3df44ab9022805b00547ed8067002e3c7c14b800b1fea189497b8025808e400200bc00b1fea075c00a8fdb04ce005c7f4800b1fea00547ed802d00723df40218fc90526009402e81b10c2a00d2021c05d0c3a09840d84039802e3fa400a8fdb261e019a01ac5c12035009600a8fdb04ce407c01680171fd200547ed805d004a3f249878f7d126e4a6a016c0151fb6019c0168f8d002e3fa400a8fdb00ba002c7fa8031261e0a4c7be819504ce022c3c48787220a200c01d87d52046407c02585c11e8a0d4480d402d802e3fa480880151fb647d4800802d004a3f24312829304ce1f5480f864b0b821a1c492901a805b40448fa9001002a49447ed4017802a3f6c02e800b1fea00c41358017006a1f5c3c6881b1cfa022c808819b1f1a47d40164035802a3f6c0058ff5006200e47aa80351d263e3201ac0151fb60174135800b1fea00c401c8035200202243c387991eaa00947e491f500fa40440218f7d036217644284043841600547ed804f023e009c05582df01d500e601a9001002a3f6c27a87d5203d00d600a8fdb04d601740058ff50062460400a823e805b46948004025802a01aa00bc00b03ae3fd200ac00b1fea00541478f1f03ae002c7fa801505123f2401680171efa002c7fa8015051e3c7c018828d1fd20a247e4825b041a4c5c2968f551f1a204c74b8f44802f002c7fa8015051e3c7c1468fe905123f2480584b504ed005600b8115002a044c03880ff284500560858f55008201c4a118651271e10e400a900b006a009480084d11e7e121a012cf8d00c2002c7fa8e2711a63f2430e8651271e0d8c03880151efa11f424e80392022136405f8025015100e610187a6804b389c4698fc9002a3df43288fe9037e009426c91fd204500d6020800b1fea389c4698fc90ca24e3c03880151efa45047f4934f200212740058ff504e2497a012c00b1fea127413883ec802b1944106800b1c4e38ac00a8531004a3c7c1b08071271e010c9659011284610e4101811f035637e41c3802707de42ec159858b07ee02cc1a980c2804b402c0058ff5006212d401a8f8d00b600e47e4930f26563fa4811819b0c320094043403984e6402c01a8f8d00b6002c7fa861d096a00c44344035a0161944106800b1fea389c08f914100f605247f4829b05b209f47e48035200247d480881a700723d544098e531e8900e60058ff5096a00c402c824101163d143c380490f3249e401340359c4e01ec14d8fc922823fa413e800b1fea402c25a803100be1de2016c8110f1100560058ff5002a4c3c7e491411f1a00b478f865f0936134480080690902204440a402da016002c7fa8015261e3f2430e803d22823e3402d84b504e621a2012d02b0f11005600a8115002f03fc5fd4015841a01c4021942305b200543f7811f0936134401380f1200202ac7aa8065002d0056038942305b219449c784391c4e234c7e480431fd208340058ff51f1a4b3c1c7832d004e02ac00a849b09a2400403480171eaa02c47a282711d2d005e92c8480802b010c10680710ca2) (ReplayFast.packedGroup 6 0x117c1fc83d307aa3d6a03ec413214a056448981531ed601f403c845b08ba3fb42908ffa8027037c478818708ba11842cf85410efe212c2e385970352246400989a28353037c22e84610b3e15043bf884b0b8e165c4788187035224640d0c1a1233906a606f859f08ba11842a0877f1096171c2cb88f110661e144ed842308ca3b1c4bc419d8b2e171a0c3c45d08c2167c2a088330f5e1f040e4819d03e20f540c3859711ee07c420d89a3205e04940d483971c99069e02181e2834303d411e4013882610d400940b9882610d405c40df938202ae06f899d015649d44ea40aba3ca26e4120820d03b2069c05581ad1bb226b410589130342233a106c1a711e107660d381d9048102ae8f285a50b5223a40558908834f4e1c12081c70e6e47940d689ad1372233c10685a5034e244c41b8153139e166c0c3424d8e661f6a121d4270b362cea120c0df1339061e230845d030d08fe39c87f0847b03bc02193dc844f46f428481d303a2089c0ba84952715089e023801f08f614a210dc47b003d037e11389d50b5e174411389d508c2117c4e7873501be23c40e3859b043615e44dc8cb31226169c107421b844e27540d689ad0ae2086c659891281bf089c4ea81ad135a4f74a9383d91aee15c40a5821b01be244a113d15b0afe456c0d689ad0ae226e410d8203122634244c7421b9372233c106819c8433075c108c53b1b25083e3fb87da841b26e4105c567119d080e3a18363040508163968000833b169c0ce87712ae1080e3968719000107ae76886970f8a45420f3c0b522a1061e0c3882d0a8106de0db874083b302ac47841d78392118422f85890f8207c20e5c401282506de34b8ed083631a5c87d41ad8afa456a0d5c0a3021d069e2d381a1833a20cc3e088d6833b118422e81590a81065632c82d6831b42cc44e89ae830f117c23087e082f71034270415188023d949b9414d829a0e741d08c6c829b29041cc8a58826f021465180b2823f03ec17b4013802622aa08ec0130499041600988928203004c44140eb802622ca06fc0130d91033600988128187004c39840bf80261a4205dc013112902e6009889e8157004c0f3408b802606da043c0130e39021600985c28103004c2ee407d80261142036c01302f501ae00986ec80d3004c3524067802604da032c0130d45018e009867280bf004c334405d8026198a02dc01302010166009865280a7004c31b4051802618b2027c0130c51012e00986088093004c6a640478026181a022c0130a95010e0098522804f004c282402380260b9a00fc013004d0066418822e8027011400981050616266a009c0430026011c08288b913360c044b44013809e24d402180470092004c107820b132e18042f9820d003e0a7400c86b107d2110408282f305f2042c4b08f428033539c02380191d8e0f0a00cc20b041a0a7405285fb0032084421e8023072a1c9c2c18499068d008e00c802326da062200fc04f126a010c0238049041e082c4cb820d0032008c108801f052e041418a8ec7099a10f41c5838d0e4e062200fc04b0085004e107820b132e1ce4023820d0026006400f927707d2110417a86bd12920f0c2d785d523ca1d2c320404f9aee010a025c0d7022d01260218ec70086011c2fd85f30c0a1c444e680491222266c000896f0e52478c46689d31b26229c3c2846512e501260218047009224444cd896f020a102c3898301009611241cb89a712d1012e10587fd0ffe42cc85b80d712ba044ca8380e3111501264c685fb0c0a1cac00080490be61814388891123c6274c9cb89b68093083400c8023099a061c1e18b54808f1ed40a6404380860116022814c808723bc4cd89290086011c08283010ec6238c4b4404784160122021c99b1252082c3b48fcb0086041402389ca809327347e58105008f0af415f86fe808b0adc0824043861e041201ec3e70b1e1d4a01dc0d70b7600e607e880c806f035c2774035823200cc005403192e23f2a016c89d216616a40f893a91b2500ae6e7804f0a5d009611386d0802b0464030876a8017018405686ba8003005480a800b1fea0004259900a800300b40128f1f00163fd4018803710ca1e3498b8f5510be44140008fdb041a00ac00a90150c1e402c26f883f09ea02240468f45203e016c4998f8d1fd2204c01a4037802a405419f802d002a40540058ff52526407c0128f1f0062183c3368639200200dc0448789220a32c201bc05905b9009680580251fb6005480a863b005a002c7fa86e71cb621b47a2810b1ea90096016802b002a40540058ff51c4e01c401b86330c724004267900b20221b9c012803920363a9c7e482871bca18bc8118507121500e600a901520161b9c016800b1fea19c442f9105107e3d1401c93311f9100e6143856e806f005480a833f006e00b40058ff5002a40543079030806f00b40058ff5002a405430780371e8a00f47e482870ade406c371866d10be4414235402d80763c7c00a9015007200b480d80471fb601c4021901f04b6005480a8e271c5615bc315804526a23d141188de510ae0b0c13f865d1fd240041a2837d1eb244641768f54808f005413490148087096c00a90151c4e38ac140826904ea09fc78f8fdb1f923fa4022885704ad00b612d8015202a002c7fa828104d209d413f8f1f1fb63f247f4802d1e8a3d2c3508f551f02))) (q (q (ReplayFast.packedGroup 6 0x1b941c342cf877a0b3a101c531040512b639d891689570ab46a844a5887217a224fc42111d5126620e8900892f10849f94087882a021a24ac41f08422ca2243c41f0846108459544838b2e10041fc44818b320ffc1fc447f91421eec113445f81c60b8c22f446f86122d92006c7a50019118608a90091f223f4a22fcf6909f60b7c886905488bb0c0450f445b872e0a72228c027022502fe2f680be886b15cc903441390920a7685b939505390fbe35a8da087db140448d43e98a020c5a1eac28104ce41621e9c56918790dae0b5836a86e30dc416643cf8b2e42e21e6c6ad0ebd0d4602381c4830f188486d417d8b66061a00bc17d002d0a86150835105310f2e2da8859221a1f9a1d5d4850e82101c5654393870e424436e9096870f1b64371909286df0b4c31582cc86db4ecc002436b8af6221a1b4c4c3096e3caa1b3c6c527a50d9605d886e827704eca4e43638ec638ba1b0c5bf1af50a161428790815716d405543538b2e166457043518c4a1a0202dc5730a12016c443434d8cf63e621a5c84910a61e1416b4349a1662274a459305279d0d1e8ba83459c6238bc8de433f867e0d142508dc8868b3ff425d8f14867f3fb47f984af1e250cee0e8946a865f1da48a7431b8e720ab441743178b461ee20a6c317029a327218bc14d062d06160c2817d003d0c5e52583a518c50c562118847253e214a011c6af0d4e008a17cc42308c90bb61768a4f07322912176c3a1074a3192173c3fb0ee505ae0ba816a85bb4f1c6df416b82d6007a16dc43927810ade15682b685af1004a639412859f04fc6d442c7880a077a161c5ef0bf90afe2bf85d0856f1b3c45a890e853f11046f6429d8f6642ba09ec47909d1036e09e80db24550a6e39d91348527048c00f40158e3620ac13d401380260052005c01300150a2e00987dc801b004c006428780261dda142c0130ed50a0e009882084f7004c41142798606302a0d6d02f039a06b400285ad0a2e456a13bc59b1c71037606e81a684df0c04621426d92ea2122135c1eb26f909a62cc8aec84c70e848914261a1de212212fc9750f75095e21883b31c99093e3dd87bd0eea1faca824201882a087c1938200848705ec120c6d92ab5086e03080e5041f1ecc009840d0b36509c0ef811900664baa106c42f0e6e0724859889d06de1fca015c22b26b600aa0cac327075e4c7a025c2ad08720bbc5c291531b72093c02540df8b361ec44488e6f290900d6a4580352a91013638988e0806b004c01a90a2802706540e78013009a090a009c0df1372167c4e78013081a1cd406f8599038e118422f824083cb10f439380b8832b065448941d7814204420cac01301be16640ca81d7041906560ca81d78e6a273a0cac013038e117c23080df0b32168c3fa889903ae065438190c3139d075e06f85a3024a07944e741958026037c2cc85a308be11840e385890f82158410787390a5e086c1e583ff080a10340eb89a312f2054c6e08995229a3b0c46a89bd077614242da92070382155c03980490329086e10d8013038e117c23080df0b32168c3fa88990d2e52144e7421b8026037c2cc85a308be11840e385890f6e433c0ef420f81be168c10d80130b32071c230845f13b61cd410742418b121fd43db88990481090e4ea821b81be1684009859908c2117c39b81c70fea226410d87b7139e1034120c983047f53643a04227a79e519ca45421b8026037c2cc81c708c2117c39b85a10b1108662dd80fd09f907ee2848dac83cb004c0e3846108be090a0d4c3ff02c6169c47541878aea089a055c72711e9004e0558013138102e62dc821a816320d4232405b8a1223b4a4e80cd22a1004e00988f080731254ab34013939e004c01c8d77039a233c2b289d51372013639c860a8073004c01c89b90aca158c02d87350b2e16844dc804d0aca035c058404d88c2117c0e4936b0099016e06b805b22a22312058d3e9115d01362178218807300e40e681e507c246f201cc013119e15a43a180ab1d8e26b48f489130b6e4ffc05c898f0ec626741e183a11fd5004e00988f1047e1cdc06f89cf0b2e26e401c804d0162083445740b1809a165c2db93ff117602c405c88c0816310a42d0873708c2117422f8f5b1aaa061c7088e0706da15346e6404d8b2e16843a187370156118422f804d122636c4058404d8b2e1cdc10640399372165c2d0873708c2117c10680391eb606a402689128353116c70085211c2100e639b8597041a26e40d489050b6e035c01c41a98b2e118422f87370b423d6c1e685c7109242dc39f88530f0a0f4c6aa85e70bca177c0d48db310f21c22058cf5b0ec638b2036d1bd0e76001476880450ae611cc9fb404d8b6e116c22e8873086a48ac05881fb00da01347f8854d1fd908fe00988f1137208fc4ea423d886e1d64885421b8ea21d543608768841b118422f81c90b463d6a105d1bd01d6074c0e88e0301f2086a0ecc0ff01d5004e00988f082e705a40b98084802735dc009405b83ca54241ec805a8027004c467413780fa10ec0fb8179010a04dc0d3407d81ea4fea009c01302b201f446e815b11ca10ec9c2418788c2117c2e38187108e0f3c1e687f680fb004c0ad815901be167c03e81d9139e116c230845f0e6a165c2008f5b030e380470881970a4236aa0ecc153120a260421d904483530fec1d2818788c2) (ReplayFast.packedGroup 6 0xdcc03e42918c560d6414893a480fb01f409e8c6c80fb32cc03e417982f2020421d44438b7a110c39c88c88a471404847407d827a148c1b9807d19bd14de6648563197d01f603e81710a6d195e65f865383d6337229bc72d0a6e0002291c13d0a460dcc7638ade8c9f256457a463ba16e1ecc2068983284e1d0405a81250d2e202202ec1cf0b76017410c4523827a148c216837319ba16640e782190c6a1acc135939e8c6b46f402d80048c67359c2dbc849047f1ecc85b823f2af5046e2b2856303d6299a067c42d0e6e0a9c2048599038e359c9cf8bab067a211c42488530d6e1c6434f87f30f662614067811b03b911468de805d06d905b63598218827b04f461185b7027a03f445e902502ce05b42288301060a2dca30cc5bd01fa51022dbccb30c3204f420f85b7007603f42dd84fd159e2b444f28ac90d66165c49545b7883e16dc01d80fd11da13f45678ad113ca2b1c35985970ad24e7a30cc5bb01fa13e427e865507fe073c02e86190c75156607a94b2887718846a48559206d07e63d990b70c6504f60d58ec70c6a2b0431a816f07fe16645188c45111e21243d990b703be02d42778c550d2e14fa02ec6bf095a0174022813c82df073c07e88ed000a46f2077c0a103e901f621d832703f20ec40b78d4500fa03ba31accb30c69146e2b4851a8a9f0c042a7464d86020c2460b417982f2553a323c17119f518d631a858981b2162231ac1ab0c69190617d94a2835703f42dd8171117a059c0b684f9010213f40d593008c6b3b1c31a83888c7716ec07e841f088a13f4359830108ba0c240d28c188c6b54cc20f80fd060230745108635034918de00280ea834b16642d0939f266622dc0d294388c6b1acca1f46339cde14fa318d3432a9118be2df937d0b06404a316c5011ad112962cf841d0802165c1d084a48c570364356873d06b118a674591da86f31c641bc43518aea0d42311c0d70225188639287210be701142774141a7d205042f943f387e60bd21c2c75907091876061860901010a4e04b81b50525186e3af812c8c33493c25680228c2f13bc8e284ea8af305a4a71410f8bf2043a25fd4d9130512c69ca924e86d312c41b48578896312c425e84bf1e5d15ae04d8095003d159e2b38cf4871715ac1c5410587ca0ac408245df8c2e177c6248305177d185e6188ccf060e2e9a30ac06316bd184600992e88c1f06ec05094ac8c1b1b142ff460b81e2500a304c32d026a4e720fdc57503f5181e385801a8c0b0c2c1808b86844f42cc44e82268c03477c824810c8ba3028c2c081c488eb0eb4193953d0d0651bc32688f283ff343439694530001060e08b85d1010105fe07e85bb09fa02fc27c410181f6060c2dd81ff09fa05fc0bc84f901024c0458884eb08ea04022b3c56719d117f622285e68bdb16e407f94a48bcf179c6434395a4aa0e52031c063012e17b2077c0ef014217940dd4533855a14ca2fdc10d055e17e607c801e8be705cc0dd40639aba22f41f2816702da018c01393ae8bdb22f407e816702da009c086453383fe152421f80fb02ce05b4299802703ad02761228b7f09560edc04e45e98122007a2f3d50b1781027607b80f1013a007a230c43d22664bfc23087548bcb04cc0a1801e8bc70edca6d45e180be4f7a0c3c21f077a061a2efc31106122e1a157c2af275d1776006812e8413081c10487f28bb71c6452545d98d6a3a7a22ec5d908ba295a2ecc3090606285a032c4310eb21b0c032874e8ba303e49f6404b882a012a2e1c40d10891706507839f1499164e0c687b08b1703dc3678eaa83530e640d4458981fa044a2bcd071210a12e479b4577879214141e3428b82320a2a2b6c397039514fe2cb9506826f15942d084290e3204dc2c38d5482b716843d887b30f6e2274424889b279e1b5c2e441379b0e056c29f40cf8e6e10b45d587f90e2a1c5c13d4065a6d2115c1ee838305e9013e03e813701de013c0d3804307b6033c0428065273915762cf88b08ab72c9c1878b128a9f0c24558438986022aca08fc5bd11ea1b0c07d811f071225022a6c7390882432c15684151bae4e84078811d004e510c363454ba9560ee415b45458e720bbc15684cb023a4e843b44543890e1192252c56507f1092e06a83af043e436c31082af00ce024c12593ac86b71294586432587d60f741ad427b864a09ea29fc7190a8514de9d38c9c8a6703ec36681fe8a0f03e4283452d885e231a292cd871681148e1b98cde8a4310bc4638aea8a3f10ac463451b8a02172a28cd14f01561da20cbc42104c5027e1ff85990b46108404f85c707f2065c9f94517814a045a264c4c900bd141e04a81148a0b10e48d0414b81fe4f4a09cc14b02720162281c0f70833091c17b436f8872073420c82ad01aa378c14d836f0c35067e1878aac813f0ffc281809f28261ec40cf88748a07428c1ff809f034a504a27acaab061e2b2a273c3c716463faa26fc0410151136e07f93f089a70f247f58577074e4772266cb0d042a2c7a1b3c0ff06cd132e1d694aa8993009c1b744c780ba1bd2261c40f24e51306216873714d112ee67885691509117e2b48c3e862f1aac89d42df862e117c35980e305bd12de5a8856913f9118632b814885bf0b7c23044afa4ca1d7a1e9c3d31461065e0cb84da8353109c0d440198c56006204fc599013d02fe90980be870f)) (q (ReplayFast.packedGroup 6 0x2b7c13d8bf88577052c66e427b84f6260c15d948486b704ec199804d053e020c5b6860b0296165c2d085c710a61e140418333009a2d2458f88411b660c2c389835b168111ee2b485650ac2165c315850903d6170c2a98ca684f718f485b90c30df642dc39a840d290a430c4c287f30c261a3413d41f583ea04ea0a5d0ab0276020c0fa818b2a9e0ccc02684330d8a11ec0a546318ad233b2305c08316d5176e2808a648aa71eec4a744b78b2e103425b45038a02172226accc7272e336a233c46714d904ee199804d0aa604ec3178e3103b104ee199804d0166140c26a85610a1a04ea26ac553201a126c80985db014a136426784d5202e400c7fb86e70c7236247e5935109d1176e199922d009915ae341861f1da102ce15980f1018e02ca281c56b022a045c07b808088f7182c281814f8102007c23d814f0132348a2a9c333009a17b433a44f1a7220452262c0ff11d90d3ea43834f293d11c6199804d0866103c33a8454834b108c0d24469a97e21221eac3d51e4d119e298872d000211762ed8a82887f10242cc81dc86b303ec21f81cf055a105423380d922a6154a1a3c2ad082a510a041c33303fa013602690ab01050b562cb859913dd0a7652593971505020e041804d007a01f487f89fd14963b0c859884704f309e42cf85310b8e05ce0b98a8084f3165c540426b81f203cc04088ad003d020e01e804d06aa01f404142698e7216e42ca40838106147c2cc859701df3b1c57d4083a156020ca188b41026e2db2041cb6b0b2e157442480831d7e25d454a40838b2e157442490b716ca121458f404d80fa0d5401e804d010627f42988a8101de3b1c0b9c26b13d903be4658597083e0b1418089ed1d7e2882041ca59009b013401e835500fa020c077851f0b2e0c0418284711d8e196c10f835881df020c20f85650b3e3b1c244855d10921ecc18280ef0d5a09a40b98a9484d32c3c3188a9681df11dc041cb490a3e3b1c1a9404d807a167c298835500fa01340418a59083e3b1c18489eb14fa37d40b9408381061ed4077851f013e55c42cb90b315ee211c6b485012aaa03648a840ef883e12242ae830915260a745b340838aca1ed41a9851f0aba2d2c5478b471092213420687b3216e207c0ee81df0e821cfc09280b50d2e1c0c16a84f1160a11a42398b430a02020c33384c4809b00f41aa807d08ba3b1c02640699982140466c404d809a165c3268352809b147c1e9403d84f20d1c01e840f00fa03bc02683bb1afa369c1349573089e34041f1841b16ae2bac1ba87bb109207c40f985c702a6038c2b081c3022606fc04880c500d103be13c8347007a103c03e804d0776371c3ac90e71a0255cc1f1841b16ae03bc57583750f7607c40f9815301c6183c09985e8809b0d5403e803d068e09e43318b57286219a421585a304d218ac2e388490f6642dc3be93f302a629bc68290b91aaa01346574669868e2bac331d0ff007909e61aa807d007a0d1c2df82791ce62d5c87f826901b210ac331862b27de50a213cc355068e09e467d4663a1fe2baa315d37d03d6340230bc5b90c2e13f22f4c1150226024404045bd95fe2adc2918ae6897f170c3dd44b782b60772256c0970bd111b604b8091003e02049d740cd819a070a1b1c5610c5612da1a3c34703eb18d41a283f503ea03a407543478b7e082c3af8344841716d439c820b01d60cec23480f9010213aa162c40d0b4650a49f985c722020a2a14ec41508022124429846d053905ce240839702e500f61b185bd068e0d541628ec704d200f46808aeb1a0614742c984bf2a0d0b161b18cc8807b1b046f682c50b7200f427b874d087a12b4397465b9446027c55a44518b6611441fa817c8bb3051c2ba883a86c70d8c1a345bd868e01f41b18b5687cf02840c143638b7e16cc22883e71bda0d8a244c5970b322a5a23bc301163d09a62cb826888b71a7420585d8868f0d1c67d8355068e0c2466444138b3210ac2d193f32852171c03080e5109242dc20944178142054c354436b8a1216cc24480a309ba11dc1b580f309f1104e41e820e87af16cc9eb43d387a60c241808b1c87a72d1c1818b1686af036476043558572308a18ec6df0dca3a7a0b9c4150826067209fc327082e04fc9e681730c1d0a161429434859f165c2428501270503be87383e30776115c20780ef242d0ae61e982b90776103c62a807d16520b3c7a68d7d21ce2b0421b829d18ae11fc09e42cf8b460eec2078bdb028e174461e852318a2115c3ac932321ce04f41f185750a120d5c86080a106a90ae603e8b29186a0f4c62a90c515820ae40f58005187a158c0be8c448573100421085a30392165c39a85c7090621243fd87b3216e253429f870305722b0422d8e6f17b50ae61cb8417027e39149d5831d18560f5c1cf82b917160b3c5ed445b882a10842d185970b8e120422d88488517018414581dc82bb168c8598d85214207cc195887b02ba16f22eec0330bb90f4e1e98c228b7b00cc00543d380fa196c51890ff158216f41e981eb18a916f687f8ac10b322ca42d1840f2172171c61585bd1091197e34b924e8cbb073431a465b80fa30d45188ec71652027c560465995520c3c55f462b88e6521c9fb870d008a13a22dec327075a0dd462a407d86e601f209ecc450e5a000462b8719185501f603e813d186910ee2fb94c080fb) (q (ReplayFast.packedGroup 6 0x168c15d8199002a0c9c1d8843910924fac1ba408381060d9c03440bb91222264859878305d1020e00a90c527962b7c00a93cb077a2fe42d185990106337405d8199878e171a05dc40910921ecc85b81df0e7e1d0405a87030d2e19049a340838b3200549e583bd01420acc03485a3028e15d428481c102a6337404184bf03e1020e217842701763282034c01501060ec415a90c500d20a7c0cc83a1861e0c2c5504199866600548628069056a020c1d8829f2a66168c0c98599061e06642e385611a220bbe0fa8446833354cc42487b303310a7e559828b853e54cc21085a3066600540a381930516171c2b091f90e06306c39f81f508322242145c29f2a6610842d18847109242cc3d990a103e60a2c60d4083856a01a423c80828333111c6884083856a0ccc00a90c52a66108404180690b46064c14f83a103320bbc85081f30ac207d4559828b92aa0a2a23cc30f06162f1a177c5a305de0a7c2e342ef908e42cc1778bf0856b020c00a90c52796168c1a982b50b8e3374238c53703d62b7a15ac0152796431403482b507622fe41a98849216e337424584850e0618ec56e42b58106005486293cb0b462fe456f8599056a171c66e83c783d614da041c0690666005486281930aea17640419533078e11c418781f515ea111e2cb84210b46037c20cc19d10e907d600a81470f661edc3ff889b248225341cb81f4878f54cc21085a3053e066485081f307420f1c5588bef12a22de414590dd09310f1e1888b7a8743305c1888b7c8107005486293cb06a614242ba814717f2337420583a1112222643c18333002a4f2c1a985a32166064c56f808305d306740f84083885e109c0418ca0833b42cc39a81c903e6082414540698666005486293cb0b46051c1de80a100d20acc1e3844705d211c40ce830f0ac207040a990a121661062238c30f1a210ba642487b3216e0c3c68885972a0e39bc17444478b46064c14f81992142054c0e0856118360b5455942b3877a0c9c1228b7f281e1d2400f80f1056635421e3c3530b462fe415a85c70ac214dc0e0815319ba0f1c44890b303e2109c64e43c7881606da15ac84710920f1c85990b7056a121464d8ec3198d0ad66658163193d01a600a80a1077a43142d181470aea0ad40e0815300d242848598199061e344420cc0df15e9066614f8c1b03323052034c015279643141e385bf0ed214242ba85a3028e0d4c2e48bf900d2102c29587030e1e1c3439f8891216607c4a588427194216d42f040698aea0dac03443c78b46211c42490b3216e42840f884271936327c569883d17d90e86868848a86c705f429b435b838a06ec2b08e1e827f0ec409f434f88420ff42d185c707f20d3c2af8846869f0ff42d185c7062a0c3c65b42ef9d86302a103cbf517f905762cc842102ba081c10642b588720ad2174c30f15e90b56210840d0e6a168c0e485c72a064fcc42487b3130a0a2a15dc0152796337215ac2451365002ea58800b29150a7e2cb859915690a760fe8b1e84f707f400a93cb1691098e862801484c306dc57141f58e0647e20b9c5bf26ae05f20aac59f02c6052ea99849e8277058c24f40838b7e0a7c6bd4015802a0ccc02685bf0106132c09d85450ec504ee265935721f9020e00a8415066601341569381002a0ccc02693b7027616fc3b48015066601340778415055a036404190db05a61a5c1e38feb14b217042238a830a7e4aa4525413b802a0ccc0268415055a4e0400a8333009a4edc23840ef86660134077829f002a0ccc02680ef0e7216fc09d82ef09964ae209dc333009a03bc2df8d7b002a03bc199854b009903be00a841506660134156938101de16fc199804d002a1d7c9c68415055a03641f890db059a001c28285771d8e3fac09d809f07422b5a09dc13b19ba11ec56f413b86a6168c85c85c7193e098456940ef8b7e1d7c041c333009a020c00a938d082a0ab406c83f121b60b34003850509cd02ae4fc856313ed019e0e485c7108e42cc424842f273e3554a4594b1130a1a3431e87150a7a0a0c7ad80af0f41005603380151d8e07d40b94067802a0ccc03380ab1d8e0b5452c8a81119603bc4f640bb8d8616d48a2871f0e46011415a80bb0e1e11e488440ab8276130c0338015066602ac76382d5029610bc54088cb058a27b20a5c2d5150a297446c89f101df108416240ab80ce005407780ab053a29b2055ca811506165c05540ef8666013419383ad01de165c16a8a8529ba3ee2077c3ad064e0ccc026840f0b46171c4238849299e42dc5428a2509160dd438191bf13e1019e00a806681570ccc02685a30b8e211c44e90b3086643244a282eb05d2411a033c08313f900567638067002a052c09d95330b7e020c2b485650666013407785a3013e10841318ad715d62b8c13d80ab0ec60d3c1d48fea81df0d8c5ab40679d8e052c00a85690cae2b7a00ac13b066601341ad81c90b46055404f842101de1cd42cb8401033a120c85c9503118e4fcc42483970752038c0a990b7130a14fc4a6801504f640fc065806711ce32ec5d186c3083100563098841273e18f437d868d002909ee56b827b032a2a8a077c35b02aa027c077427b95ae2bf40558aea82ab052c09d8333009a055414f8cde82ab0d6c2d182bb0b2e171c4248847216642e40e4814b085e4e7c6aa94b102aa3b1c85b87b30666) (ReplayFast.packedGroup 6 0x22420cecccb03d6079a034c06903d606720f3c5990b46333465e80b70a0506762b18cc3272e32620bacc670ac603ac63441198bda05d205bc847216652c442487b30b32102421f957b016e04620bac00d002601842cc85a30b8e21243d9884705b200f40ce817517bd067642487b3108e42cc2cc82d9081210fcabd803319be52c408cc11902a105d620282c7180a04ac0938bfd02a342cc0e4800b8e6e10bc104800a80c3003456f401383562d24006c151182a00340098151033a1ce403080eb04dd01862b085b909fa01840ba419d8ac20674137836b033a18dc137419d8ac2158c0ce80bf814611cc8a88ed109ba031c05f864303cd06761808c3a82a3004c187830917b50186051847300c102b61ff81508027067400980ad0019067e0ba8cfa815b02cc2b0819f04c207ac0568cfc84c300140cf81d919f5067e2b18ceb03d634420cec01315e9054624f853b0c0d004e16c80130b4600342df82610b320c3c2f68765068a05446078c0d03d6090c2808bfe82a31584187803d0ac6052c0ce815d1806028c23981eb22a213740978bf282972fa40f58be0815b028c239949f09ba1244023401383562d9418781ab163d0036009814b1bce00342cc815080c33b44a8b84e2801b168c0c99503092e171c03088490f660c3c006819f21465524184812b024e02b449e82848297004c0d5828a8027052c00982630b322bd2131c0130b3209861878ab283eb16040f3d49d091a011a097c48d0c39004e21085a30b8e4fcc42981530f0a004c09783fb05ce0fe41cb83a3053904be01e826917c9004e2d185c710a61e1442487b308424fcc0a9950303260c3c006819f05ce0c448519549025602b4a1a87910026251c2f1891e801b018401e84f51286428caa48033023204bc056800c829706ac24481ab16ca052c0d5830f0dbe17b46c08b20829707d42e5814b10921ecc0d582632a92079c5a8414b8356052c2808b648297052c0fac59904c5052e2e588530f0a21243d9849b035600f40a585ed03ea09841fd90a32a9202d42758db71f7a0ce443082ab861e2c820a5c1ab007a2ccc58e82e706162cfc58580a1076e0914a04814b05ed0aa60d58b48853f42cc44e8211842252c2106c03d17cd05761ff82e702ba1ff209dc3990275059644e806103921cdc3a387450c7a0a7c3f98165041a0c8c3d5429f85520aac36a416583921cdc10687f30642059214ecbc729b632da145c3d30ab509ee1c48ac084d30c3c646426383562a520cfc4210b460fec9f983f902a60e641d1819e84c32a241878a9283eb00f40efcb33061e2c520cfc15103be178c0cf8cb683bf0e8454c41c1816a0b1a02ac0551e160cfa0cecc1f03d6301a0ccd2f100f9064601e8acc82eb158c67541738ac60b3a0b5c41f08462b120aacd87214e0b9a0a3c14715f905462a78658829f15a42b18a528297192c15040f183860434078816a828f1c6456b40e7816617a407b80cf81024eec00f408383a21434134406999c24e5c64f4067867a1a7c033403d84c6039c1998069007a01f415c808316d62a5406783011691033e1998015028e167c1dd85d116a2158c29180cf16ca114c5b640838666020c073c2632aea0ccc034803d01ce052c15c814f0a620544180847082a30c0466e414f866601a401e80e70ac60ae42158015028e167c0c9814f02a1039e00a90c52aea0054862833300d200f42cf85c710921ecc15c842b27e6057c423942901ce03940a58015032605541808adf17060674ab1957b134217720aac42b066600540c98ab3170606740ee81df12b617720a5c33300d20ae42158015028e00f4298807d1bb2103c1dd814b0ac255d41ad81bf0142024419481912959054660d8ab3081a02ec861414f98061c0c883414b802a3764aba8333002a0eec2078069057210ac0a393f302a6183c1f1844e810701a403e8b1e80d301a400a81fd218a2a54041814f07fe166403481fd02a22dac5ab814b0c65054600a814f088a05ca0a7c06904f5052e2b18b6b03d62d42041c29d00d30054862808300d2052c0a782b306162a8a0a7c06901060054862814f02a22bac56b8aa3073e05520a8c14f00d2020c00a90c5028e15d42848afb0b2e2b5c551839f21a205420a7c08302960ff40348421002a43140a78afb0b2e2bac56b81631d864fcc3dd8563216e09820a7c0150aea4b040e081750166053a0a5c015218a2acc034c0690332020c1ff859908420ccc00a90c50392064c0a582b50e6a037c223820903ea1584162414b87fe166421081c9066600540c9814b0e6a037c10490b3058a42842b08416829700540508599029615840e0815321421eec3d99549016a4544680856319d9052e2cc85a30b8e540c42480e30f663a3caa4406981060054862806907620acc145406981060ffc2cc84210666005486285a3032601a41458c1b072e0b54920814b0ac21ff40fa819c80d3066404183ff0b32108403485a3066600540c98c1b05aa02ec3a0869717e2302c9cb8563183a3d74601419981060ffc1998015218a064c2ba85d903320a7c17782b586162f3214fc015258215d42cc80a10382054c0ba90a10f761eccaa480b5022203c40a7419980d200542ba80830a120664850815306ce070605086a8833316643dd85c31835020e00a90c527962b7c00a90c52796020c1a985d900d2))))) (q (q (q (ReplayFast.packedGroup 6 0x1dc6018077000a05f40098c0b001a004c454884912ea306a006c013001a37645594013802601de0978e7e80cf1214106817480ab05f40cf402b87ba4322009c0770b460034033859900260efc05082fb01764092009c0550056004c108402b80ee019c2cc800d00aa168c01e802b016e1cd40a287bb1092171c45480f102a20ed4a1886d303260d9c0b284511959059620481c9084e0c7c0f981f101c6044c05a957b0f621fcc153816518ad054622b875902a205cc217842b18ad05ce2b085a303e607c40718153037e04d42f4415188664fac8d54145881208fa078c06700ee166400680551bb200f40f3856308a2320205bc03d192601dc204800d016e0e5c1da8bcd1972085417f8fcb18aa1d642258d15272e51cc68087b10fc615d4284843f21a60d0a05bc457179a085417f8fb718aa09f41cd827f23563c3465c8fc107ba025c0ae86ef00b24d9a033c00d1bb22b8c00680552862003402a80b702a201dc6ec85970806168c57e845100ce2baa009c0ff002502de0068dd90321015600680770b4601541df80a1016e166408b8115017702d4071957b0f621ecc859884903de171c0a99218816f00346ec8ae3001a376457a800d00aa02dc21b83bf089e0f749b080a100ee168c6ec850103ea0a8c33080bb0d3a12140b982cf112e15841818781038a2bac56086e9028a04d407886b30c4d07d601e800d1bb201dc2d18437077e113c1ed81ab1b6e07d457d82cf0ac20da20fac4370c4a450c345922504660e3431f8011001e0514365405580aa02dc5e385ed05fe3142015d1df26b200aa02ac68903ea01541868bb080ab01dc2cc85a3007a140429185c910921eccabd843f016a04946498261005736dc115822d209200ac02a800f0bd651820a8c00d0177376457d40b7801a16fc131800500ee00f40fa8599081202ec05b8b91175e2ed40a88bb2816f10242cc85a3016e2f2c5e4806702fa2ee205bc5990b46140429185c9016e2f4205dc07703ea064c01e85bf046a02ec10a875f27863f2a05dc4090b32168c63c8c7518f6121421780ba846b01dc0fa84090b32168c01e85bf0d121d7c80b86671a223234689821500ce3f2c67d8575005507d60068dd9154600346ec830d15e901de006826f286206ac5b681f5014200341df85a1035600f459a902505f6031c13d8299046a01dc02383510c3a06ec5ab8b4102a60c7c1bc427b9b6e24b427441f5801a06ac6ec8a95038e09bc0d5803d166a114413d8b6d03ea2d041b388a109822ca213dc15d04d109be0d58b65001a06ac01e827b0146160414283bf0b9a070c0a2828b04de0a62145cdb7046619f427142859bb22dac18681eb150d09ee006827b01420efc14281c5026a0f9a142c1ab16a215840d585010b96212485b848516d509ee0d5803d050a09ec59a4285807a4f0a13dc689161a2d4426686791f8105ce2cf817284df051409a807b003e03cca9b426984d617a2131c75f26c107e60fc91aa84c32f3410a86671f81033606681c4842330f417f8bb082a31a7424284b708b6054437f40b7923602da0fcc3dd03f1083614f88908413168c23485c6840f2b444bd8413192107e607f936683eb2db42928b5683cf168c01e8c93159a102c2db85c6834710bca14853b1c95050605081408067168401940bf872e536a056c68f0d721dec43840698b2e0c72019c42307f100366bb8033017e1664056800d01c603fc0d185a308a209ac0ae8083033a07cca1487bb00d225d46654033815a00340d58033168e04bc135800502ba020c0be84d5193500ce0d1800d015a02fc2cc80e301fe04bc135800502ba020c0be8207033a0fa401941a3815a0aa20cec42f085630da097c0f301f209ac02384730b02143429441198b02070a05fcadf015b02b400680bf0b46038c21081f30f7642cc3fe80ff0232083416b8c1a823304bc1808c54817f04640d580be81cf039c0aec1690c1104be2cc81f8823303fc00640ad801a03fc13d402d91421eec42482110b8d00360069445035600b45a6800d015a114432985990a6e171c424897519b902b60168ade80cf1cdc2b1806680c3548c171955a805b0034a22800d00c20464097802d014611cc2c091511da252bc26e80c7008a142c0fa402d88a20ffc2cc81ab090e064c016815d0b260dfcaa480b509de075c34b80ad060230340a5c51d0e8102b62c985a30ac602b40a5830107462dd20a5c3ff007a31e4223814a82bb0c0460e402d88a206ac2438c57188a0d540ae80050b32168c61e8c2b1152158c4238481273e0d241cb86b30b1e00b40d184fa825f018413d41198356018405fc477165101860068013a04a045408980910c3a0d9a006c0130232003403085b9041613f4097853680c3158405f800506c500ce6168cc308b63302009c1190026168c006803d00c216642e388490f6642dc019957b033a02d4277869707563362019c5a30b32171c42487b3007a252c5ef8bd3058e3014215803328524fcc0728610833b004c2d180610b32171c42487b32af602d430b801300c205d40068cde82eb168c2cc85c707de02da097c0a308e61604768947509c504660068cd7001a2fe408c8061002600342f6856105b200f42df8765068a06742b1806902ea028c23984dd025e45420bac4090b3200140ba8cc3198212dc242815b13060546019812702a2) (ReplayFast.packedGroup 6 0x2d420dfc59716ca06fc2b48208833b059c0aa819d06e604a4202859916d60824318805b1a01059e1b9815503ae43fc0b341d782aa247487f8ac306e615942cf8a970856147c0ac8d6f0b0e1ef42dc80830efe09ac2a0847d09f106fe0f58cea82cf165c09ec91d0279055687f8155002606fc0b380d907e218d453641c593d207ac52f41bfa8620034518800d14420c0c53d41b38ca20e420cfc59f0b4229c20c4c7b3058d01be0378188833303fc44441638d8a183407f956e816f3b0c0b181c907f60e6418f80b6831b05646298cd9031a049475c864c831b33643d68c8e82d700f403e83fb074a05d448e80690b3e05ac23288010ff635a4280821902fe1acc9998ed115cd05f61d2841f090505d66598069007a01f448e8af91206342465b403d8076004c06a807d007a05d41b98a3682eb004c06a807d007a27945218069147e167c2f68219148a1acc2118077116e1b9445090b70a7d00f61ac803c81ab32cc06a411f93d60c244f140d586660dcc034853100260352034c069023e05d40be818d21fe15942cf85970b8e211c85980c118da0304ab88b34831b01a408f85650b3e05f42cb85c7109203044ba8acc82fb01a408f80c1192505d60cc811f823e035c0be84070b2e01a42b2859f0b8e212485b94470e81047e0c6817d080e165c03485650b3e24742e38849216e1d0434b811f02ea1d6437a86c3027b2a5428f8ac0823f06342988013027a05f42cb80690aca167c2e388530f0a24740c68adf094a119456b841f023e2b020c6c17d080e01a42cb85650b3e171c42490b70e821a5c01b817d0b2e01a42b2859f0b8e211c859891d00ba2a5446b8afc82fb05f40cf823d19ba01a40be819f034206320cfc17d00d2067c48e8a97103a50c4570419f8c3205f6034891d02fa067687f8afa82fb0ccc03485310b7e05d406b876302f9063640e8b6a82fb004c317851709a505d6034891d00ba05ce54a881d15bd01a603490ff02aa05c6009816793da09b413c413b802600541aa8ef706022852034c013002a01a452040f59dee0c0451240698026296407a80690212035c1fd859f002616fc4fe813b149610f431080b882ab004c5404109802627b454089fd069609e2034c01314b2059c0098a8302aa01a45258551021228820b3c01314b2004c518806906023bdc510406980262a0c4f68423150201a413c4165946a278c4868a3281eb00ec07a414d81f6188a07ac0130a6203d4a5380fb227a119a07ac0131462296400980f504f104f61c284428263036435682912309042618584db141903d64f6841f00d22a0206dc01313f903562df8d090ece0f0c0a6845d20cd02ee0df81c30122011a009c01306ae0032034c405109253a4429405591222264859878303e63a64163401382e6004a01ad0b70961004e00685bf01b6004ca78803519de036c01a800d002614cc65f8ceb16a206446764013806a33bc02a800d006a036c61e8ceb12b222943df801316a2522c07181b2802733ac35a8d27194e10442df80131b6243a418f8ce5251e2ec41cb823680c31b9c80b4055806a036c61e8cbf061233aa01ac0db001a16fc02a94f1006a003402a853301b601a42cc8cdf1a262db428085a30b920c444248853179e1ecc3c2809d2a92428c8b68cbb016a04941cc8187192900d6006805501b616fca7885a1001a015416c80db00d2166403085010b92211c424885321661ecc3c280bb23aa449401a8d8522da07ec9d34035a962166464e898b006902ee2d08069001a14cc5a4807716d50186034800d0a661684002859919ae2d941ff80610b8e07640cf4061908e0c548928cb680ab036c0348599001a0154693806118ae344c65d8501084a0dcc16f8b6c80c3003402a8d2701b601a42cc85bf0b420dcc030875f26c21a2405d9017031a211c2e384bd0b9102ee5b28307161901862d0859918a22ca428080d50b91015606d805519be315c1848d1280ab036c034859901ea015461a83ed19ad01560028599021201841aa830900a90186002859900c21404628805580aa02ea084cb6516920c2459440f581b6003400980f51a1204241848cb702aa191a084c171027903d62d080690b3230d466b810902e214da06dd4330019035642381fb027901862d0859900c217241a58c5480d30034a1980688193467490e80f502ce009c17d4069801a01a420880d515ea01a400684110192035627f80d503d2036c0868131017a17e2064c0c9001a01a45608165086e44441838aa282cb003406c8ec115c614040648ac12aea246c57e40c9801a01a469384110b7e4f6415b8e7080d301a488d800c80d32b7c57a817d033a01a42cb817506122b0a034c1c502ca01a41848ac303222b12034c3fb001a032407f80690146036408840698a022b9c0348ae48193168c1fd95230b92038c18888530f0a504c173839701922b640c88ada838b0c24560419d833a00340318309151506760068533062203fc54380d903ad05f60be8af4832310042cb85a300d20904270417d82ea0c241aa4175801a03648974173810609a20b2d3b70019054621c93e2828b103c23a413f88420672097cd7d027d03c6068834681df03e41eb40c586aa3082060c19301dd0136199804c817b031415740bb883e0dfa05bc425049d01de2cc82428007030400180bc802714cc03e400d8026)) (q (ReplayFast.packedGroup 6 0x3ac4f18597034203945158a2f00ce00b401a8a1281d7004c87f8a29032228bc072c01300d20684515406d80b6000c1aa806d01ca000c56081a100da016c00190ff01ae4544623835500d220744ee8c330a0230b2019c1a1085e0d544638abd21fe035c617915107f60e9461c8569006501b600180131461016e00183550026003451a8c590b2e101c02d8ac5025208240f5845e80b700340018355002628d462c85a321fe04fc61b83a5090615a40b98c3e8007004c026806d01d6000c02d85970a5a168c0d080f512ea21242e38569037d03d62cb852d081a060409487b70412226c2b481b719c9016e00981a100b601a4536405b83aa05c40ea8597002629ac48d85010389000e075806d00260134001805b01ea06842cb852081eb165c296842b039a43fc01b80b11dee18d434b818f029631a202dc06d01d6000c009804d0b2e14b407a810915962b2448d805b0a022b1a084c1cd21fe18d40ce8c6881eb165c296842b080e02c40d08ae90d6a116c74f865f155d02c62038597039a43fc06b80370c6a454434b833d016215a465e40038026013400180690212101c07a81a113d10426009804d13ca43fc09d8a3681eb165c00990ff006e1a5c3a090b70a3a11fc52940038b2e004c07a8003021227ac4f4891b00b614044f341098026073487f863502be294a001c4070b2e004c001802d13d642dc9c9803681eb004c4f2810921fe28da075c06d0856004c026811b00d203d40be85a300d2165c00680eb12ea3214424805b0b8e15a463b417d8026003453881eb031903d608d806d0856004c02680f500d200340d181558b2e00340e690ff006e18d434b8c850162333207ac013001a27c4009800d21fe03d452e411b80da004c02681550b2e046c28f81d508560034075820703d615a463d40eb881a165c2d1800d030204a43d887b7041242cc44d856903e606dc071800501d6339a08dc013001a29fc46c8413023607ac5388a6704b218d20aac06d0b2e10ac009804d02aa147c006817d03470684577417d8b2e00340e690ff006e1a5c0be80b10c6a33320bec00d18e20c246484155802600344f88a7f21fe0c2452e406d80260134036815502fa075c03481d90346320a0ecc06903021ecc23f8d0083af01a40098a6f034747a40c6c635000a07440c6417d834605f42cc8013009a075c71c8c83191e47a448d850118f1075e3d887b3113a11fc9e88cfc834705f42cc801314de29f48f485db123505f62cc851f002601345208599005a1ecc2988013058e02d48a8937d0b32147c1f78a7a82ab01b42cc8013009a00340aa8a85192e341420281290412016c25d41558b32004c006851f150501b6036815500d2068a0aac15500da05f40d1caed034318d40e883f5031b09ac075417d82fa2d743df88a50c9d05f600989ec82ab01b407dc00d15f901b607d81cd21fe01a40368ef70c6a0c04606406d80da332a07dc0fb02aa05f40c681cd0c6a0c2467e419d861231fa0aac1cd02aa18d487f8cca82ab05540c6d0ff0b46004c02681590aca472c35a818c82fb004c1848a7c82bf0c245354155a1fe004c52d40fb839a003407d806900da341207dd0ff039a004c026800d02aa03ec0af817d0c6a32120bec0d7039a00342a188010ff6058631a816082e7035c8a84161801a33fc8a8851b19cd057e009800d1509055606b8013001a057c0b08a4519220554280915118f50586009800d103a0c2453f415fa1fe03ee0068ce081cb060448e87b308fe3112016c5a3005903860068a82811b003466f403f801a2db2001c5970a5a101c39b842b0b46072472b86b508b6246c1f788a11146229444e91cb1d3e140429d85390a6a42dc4c2816102be068c34d86990dc21fd439f80e509ca1e84382820f0f1e1e5c143880b0506000c235864905ca08e43ba808d066e0cd401f400d801a00560098014801b003407094a700f903860068b350b4605cc0708069001a05f420080fb032e32049b68c6281f7004c07d417d801a324a0aac42113a10386070815506c105ce0aa800d18d90386006835501c2004c0268309191904260098309147d03ee0068a4081c300340aa8013009a31b206ec5970b3e0fec1d285650aba3ae40708483109204941e887e5216e0d043a0821329f5003600681a101f5003607d865d001a042407d80dd074a17b424a8e8302731a5c01b40dd8b2e05542df8cc91692147c06e8c34821303ec08481a116d50426006815519ba0fec2df85a3103a065c68081e51971040e75c813906dd03762dc80831af652a40818059020e037207dc0fb001a064c0eb83a50666042207dc00d033a075c0aa80fb15d6027c6598b5681f7167c0348565123a12940b9817d15ea2b5c560830f01f62acc18884ab1545075e0aa8adf123a082c664419d801a05542df819d2aea2bec48e88bf1a02107c20e8c550a3232e2084c1550b7e079431a83c31bf9003600687b50026075c084820b14d9042601e810883af055452c419d82aa3372006c00d02aa28842f68a59060228c20b3c053017105562f681550326013487f8167033a2b320dfc1eb18e50676649819d041632020cec26d111d059e0ce816721fe082c575419d82aa06740b3943106e606043db889b290a1a5c09492110e06101c2cb8193037e20f40eb820b249e54ba0ebc12911be08242808b57290e) (q (ReplayFast.packedGroup 6 0x249c6424035801600cc001802d001a31c401a81a1190900d60068013148a12940808c64806700b41b98033006a00b4015800b18de0ffc0b681a4806b00b4009800b000600f40478a3a805b00ac0058003006a00b42d0803b16662cdc01f817b0a0207ac597403f8d2e1a7402d8b14807706840158599007600b4296800b190100ee009800b148100de015800b000600343d990b713061214a4280b503622faa01ac02b0026002c01a85a1006e103401f803b16662cb403b86df034900fe01b800b002600ac01a8a37147e06444f940378016004c0158035006e2cdc01dc02b0b32002c04f852d034231a201bc00b0026290a01ac00d18e2291404f8b388067002c0068c96805700ac0058acc805b003464a800b806e00b40058003033207ac0b18002801700b401b800b006615942b481eb034206042028599001a339c671886702b632f41b98b4e806700dc016800b03d606840098003001a067c01d80330ac629ac280852302f601dc50d869700b6053a019c0130076000c5308a5f006602ac01a806714a2533450c403b801a13ca016c037001600b42b281a11a0100b6009802d14ca158c01d402d802600ec2cc8013001a2a14019802d13fd00de0058013006d00b614f802d22a100de01580430aca27b2019c565007900b63d881c0801700b42cc80330b42171c42487b30302211c20281c70e6e002c01b80130006003401f8429063e4e7c3f986b3054a118c06d403f93ea023c233402d806e00cc005804f001a000c015802d026e2bac0478a94805b2a34047802d15a900ce001800d0066166401f81810f6621242e3859d11fa0684ab9403f8016004c001800d140203540478a70805b051c102400b807e00b42d181c900060b642cc84050412171c0958127108e21240058188805b00fc01b802d0056010c4818ad6807f00dc009802b007e166420282090252038201fc00d13e22b6c1e78afe806f000c16c80370b4200fc0e38599080a171c42388490f660b1c602812b024e002c0c0810101b5002e859800a807f013401f405b81b243ea027c0130056000c4ef80d5011e27a201fc03f0005013601b804d0056010a026c013005627b4aba852c80870684575403f820200ac54a402d802600b201bc0030066166401b8013001a2a1401f85990026000c00680691ace00f453f884914021ecc85b834b058e521441e8a5d016a1a5c87d8a24806f06043d988490b8e068401b403f834229c201bc00d020255ca019c02b01f500b64f6802b805a030401580330aca073431a8c808067000c0a680330f6a00dc015802d0182077c01b8043005600b4060804d007e165c1878c8e809b1ed40218037005600b40608be503222fa2021c02b005a03040068003192e165c3da814d21fe00b4060802b031e00dc001800d17d62ce42d184212a064fcc18583f90086038c0a980bf1731010e01b802b005a03040c9800d1672325c17685a3090500fe01b802b005a0304001834f061e2cca01bd0ff005600b4060803721fe00ac01680c118de003463880d70f6a063ca23833c806f15a40b98c66805700ac019c00301ae06648a881628057073431a803f005a00cc17c88010ff6108c001800d088a0e942df87650086035c015803722a22d9c5ac862d16a500ce001800d005a00fc22283a50b7e1d9402181cd0c6a00ca021c0d70166013ca9393dd1fd6069c9cc83c080670034016802b007e2dbc01980dd16b500ce00682ab16d100ae01f83fb005a0e9400185a30842504ca8f87fd01c6032c06b8111006625b40388043214a0f640154033809a000c019800d005a00fc210881d01820554682404d801a00b401f83a507f6504c3fe889d0b46016c9dc871326661acc00184212a3e038c24f8153088a03042df8767088a013202dc02d01ae00fc1fd83a5282620043fd881d039a0582026c19309a63fac17e83c280670734019403fa1fe00b40268cdd080e00fc09c833c809b15a40b98cbe807f43fc04640338d8a00ca01aca6503222982016c00303fa43fc01680350026000c4fe8a5914da2a040c8819914f500ee0d08a6e806b004c01e806914f627f452c8191150100ce2d99047020e016a001c00306e600ec01f8033009a000c03e81cf0c6a01b46178abd084600d2036c07d001a24740b58ab8807f00fc01d804d000601f40068013043228a4359816480b713dc1b6833b09261654042850f0be50136026805d000501360268033085a000c03e805b0b32060445f87b1113a25641b98cd680b7000c1b98003039e18d401d8aeb0076000c006816b15bd013601f803b0066000c03e81cf0026013406a82190d66016c486805d023d016e31a8a52809b004c01985a1000601f452d83fb0612035410c86b326660e6402e8a6b27fe2922019c033007f0dcc00140338076000c02e802d0066165c006800300fa16ec07e821902fe068427c924f1da21954ab281f7083600fc57788bf199900fe001807d001a167c48e85bd02e900ee01d8002806b166445f4033801a3452016c01301c1000e0018b290006004c0268b35000600b40d0848900062d5c016813d006500b6009804d00062cd4019802d085a00d401bc407006e02c434b8565067900d600181a1006a01a45ac403588de43fc5a540338026000c4fe402d807e000e001805b00da00b42cb83550066068407a402d8026) (ReplayFast.packedGroup 6 0x226c0db419f876642ac21c838105e61e7c17b83dd0c024da437791670099048685583b507661d7ca7881d5024202fa0b9c1eb1e4505b61ea8f0b104d04869e181731f9503b608d8041076a42ac21c873901da11343ac812102da0422076c11b03aa01041d983b521561d3c9c680bf01da05b601b80b1297200fa08dc11b001701041d983b501fe002c8ad9197245a067c94a413b887647f2090c2ad01ea047418d829b06fa0cb426482f4823743fc03640f780820ed485593c901ee06fa020c04103f1030613b81088083115c06080f50872393485591ab07b60f7c1f08411071a0e3c12282f10c0202cc09081c50c52013402080ed023604ec1868c8c82370e9c7db8f73042a04a455940ed82da0c3408d40418c021bbc08a81130082061424780ec838b030c2bc84ad021904860898081024235020e0c1c104e209fc82541c1a0c209d481d40f588724e6a060c2eb257d02fe06580e101ea030407594b9017d06fe21c839483630dcc0fe8589032106be1d78bba835704a442a41a982720e8c07a41a78d6a4f448e5937b043622820d2c0530719068e3b48fea833f01cc267930082c71cb4019909e81fb04fc1848162817702ec188830d01f906460c880fd061205aa0cec13d061205820ccc75f10fd0646181830f016d063e183830301c1023603383730da602320c3c87f15e105d655d87b517a9033608580cc82e700fc10a8036828717aca3e404b8096136c0c7404b81a2152401e8397064e503c0a1854d023a012c00a414381a20acc0268133861600fa068c0d10211020e041826b288903460c9817302ea0e5c00683a5006e0344006819302e604cc0ba803f09b60c040164135805a00fc180800c826702c400683a5006e064c0b98175072e034406dc30f007d034600983271c36105410f824b0e063d5c40b806c81770354070830f017d025e396876300663eca012c41507ee1b1c01280d1030d00263b4800881170e1c1c986df0dce426a004c6890012405a01dc5750175008e05e93a5095a008c289873b01b20fc41ab9433012e028409985ef04621654256851301220cc40a180a10bee17bc3428d770b6616e4275815d026a220404587ed0a56030406580ef0192036c381859b0075008e06c8191004613ba0c8c0bd274a12b40508097012204cc06c85eb046213ac09a850d030e022c388852a830f0f6c9de4143835e0a4a099c0d9022e02f425680d90226493ca1980ff0266061c04183cd1b8e062201dc40d007504ce05e8143026612b42fd40038006435a0c7c0030bf9063600185668313000c2ef418180061812004c003001105fe0018a4682fb000c679417b8006543a0bac003240505ce001936482e3000c4fd416d800628720b5c00317ad05960018b2482c7000c5164161800631320afc00318bd056e0018c0882ab000c6624153800633d20a8c00319ed053e0018cf8829b000c548414b80062cc20a3c003168904fe0018a54827b000c669413b80062f8a09cc003147904de0018c7c825b000c635412b80063222093c0031915047e0018a788237000c5394111800629da084c00314e9041e0018b1a81fb000c5fb40fb800624ba07ac003141503be0018bb681d7000c5ca40e580062e1a070c00316ed03760018b0881b7000c5d040d580062e9a065c003178503260018bc48183000c54f40bf80062efa05cc003188102de0018c308163000c68340af80062d82056c00319a902ae0018b62813f000c687409d8006313a047c003182502362d885d519661d8203ec6251a6501c6150868880db000c579406b80a20032031c5a50e6e071c2cd80df21662274a58948b1b264f3c38b853d0fee02bc05640558c960542028c00300a24e1c579800319ea015418085ed189501560018055061e341a02ac0031a1a16943b1805503562d7a02ac0030846342c64394eb279e1acc02a405180c60144681800300fa33d2028c00300e2018c9c38af3182234340288d07061235ec6254051800601445af85330192312c1828bc080a3000c685842100a2312c361916101c63bec3dd90b30ffa0b5a028c0031a161cd405b8cb5000610f468580b90d82014439087250de601ac312834d06ee01a4036407d8b5e0afa03bc0a30d1101c60318c9500e232345f38309276e308a038c00324ee321a031c74300e21b4c3b080630006478467a406380e201dc3a186d30ec201f400187430da61d8404688d100c63042046c0030e861b4c3b091e116be30440d48309196a312c04e912500d21ff48b6407d80064784579407780e232045f383090406308c631809d06222e5a038c0030e864e1c3b1803715e6341c6858c110c2a108ca7593cf0d66508202ac59b0dea1a5c322948500d2028402a406d8ffe45b2034c0030bcd019e0018ce880b7000c30d404f800607fa026c0031781010e0018cb4807f000c608403d80062d7a01dd4070e7d00de0018c86806b15fc2eb4033800652d2016c003189500ae001812c802b000c68640138006342a006c00319a1002e07f922d098a03bc4354003802a000c0068199001600340348c80801b00b41b9802b001a00cc2068013005a002c00182190d6606940d0810118d204dc62d4013801a1684019802d0056004c0058003147e00f451b8a3b00ee14042628a38801b00cc016802b0026002c001800d1922291401a808f006e)))) (q (q (ReplayFast.packedGroup 6 0xfac196846c8073031c9d740018aea03ac0bb80050a1200e42d981bd008e074c8e9800081d705dc47f81c3076a1d8a073c0df03661a02004c3b70011037e2f8868a814f029c08c40bb817602c2047c08f1fdd02660768012811f3c5c0918ff880eb3c4c0b58fec80033fdc80980011e41018e00e8762806301d40188ff3023a3ff2018c16d029a3fb200ccdd500da06740188190802f11140ea8019002e006c16c84db007e0c2c06e806301dd006e00e80191a12004c00b801b007e01b418080b900c6059200dc08f00360c0404e401b89b60c2c064401780260074684817d00da005c18780b106020c2c00d809d09b6032200dc3ff061e037c05880e70ffe11241cb830b01d6136ca6780dc802f01b4009859b003a342400c83ff020e023c07887b10ffa2244a1389830036430c3a08125016a0e5c3818697002e0c941ae93ab07b20264058819109da06543014099a75e4f9c04c801f044a043a078c01d011e089c08340eb8b66037c180834902c9039e2cd823e8033342400e806d02fa0064075802301b2044c07180e70b3603c454188bf024d03c6036825f2915039e04f812b022216a41d280e681d705f401180ea803301b407880af006204b406c801902c904b6057806d00620c1406e40f180da007406c912f0226038c0788309286602c2078c09d01e2058200ec00d0006008c0f280510bda0072090c277026d039e8f9916c800717b406880130212342403680e70242000c2cd88bf006d04862cd814703ca04fc05b812d1bd60552073c06d024202c419781b1026604f408880af01ce0542099c0b1032200c40c44121824215640bc4121801a000c0368121170611243ff936d026625d40574133970611243ff87b30ffa42cc0998645130602d408980e305823bec0ad413382c204445ae815082430034016801300da166c20f8415087a19141958697016a0b4c18b82b102cd00760438121003a03cc2f441218bca04840b480c3095a045a090c3b1064e06ec30780a107b20e2a07bc0f7036200f207bc157008501d67fc8fef0242401a010c10923c21d6c5418021106e06b454089ed049a27f2010c10906e60084002807501ee01ba03ac115022e01d404080f78b5a0744a7f4021835a0dcc0c590ab004203da08fc281047503c6078948a8203052c761815e81e31eec85990b10ffa15b200cc327082a0fc415680f1258e10e400c82cc81c303447f540d581c20c3c06a40ab829e02ac04e8b5d023d00260dc915b009a04cc00483b527fe06d400b809103720e5c0068013007a040409d806c820345b43ff8509020104ee04281e2826700241d883b5001a014427f8132801300240da81b90a5614341344009809a002401183bb209210ec9c780a30276459a004c02302e6028c1b3800882e70264006408989360222000c4b9000105c6333800082df12d4000416d896600020b5c4a90001053625380008247128c00041218942000208ec49d0001018e1878062823710f40d24051888a014203ec65100f904062cd85c281ef15f4933949c804300848ed40eb829602bc0b8884f029902660c0816b060a0382049c40d0e6a164441e401f8132024c00f4027804e0dc2046c4d70119039e1ff89a481a71364032408d852a1a22043c091235101fe0218109073a00da033c0d3035204fa02ec18d021100d6371901680630ebc1004001806a019c000807f187900066768001011a2d440438cef1352030487f8ae28003019c0438ceb0eba00c421885d3000100c60738b51010e33bc0338ceb0eba00c461e842d221621fc5718ced18ee166c02e8ce500023ce43f48a6281cf33ac6b08066810f03ac04380e719d5021e03385af010e32fc3ad85d481d7019c2e28035806a32fa073c0670b5e1d5c2ea806680bb47940334035806a01745a8403580ce479467285a700ce03ac57180e719de16bc1ff82bf24ee298c6758ced032e00d2075c0671d8e35dc63b8a6323ca207467240e799da01745a8824d00cd0176046805d19d5034e06983a9074e04b2069c0d5074a03aa01acca7011a00d2043c30f180500d604386d3088a00d2043cb51000a10840698a6301ce0c240e5830f08ca05d41cb8c030f6a021c56340e78ffa42ccab88ce481a7298c210830f109e034c3dd87ff2ae2072c1888bff18e60e5c1008bac81a710843ce859b08021ecc0ee83a9072e0494210884f061e300c8588b91035e31da000c72d000255e467740c18b36116c0d34025823a009205fc16f009d017e220805f07e501fe8ad857d23ca48b405f807300fe4c042ff40bf81fe465a032c2970d1100c622b843308aa01941ee83bf00610196219800b030e10cc22a83dd08ae03fc332922c8063002c21980ff09e1002e018800b01fe16b4916915b219a13e2018d0ab006e040401e8031002a0194036800b0e26364c45087b30026039c060406580ca002c2198e4d07061832032c0312156016a018c0f708ae019407b800b271a10cc88580d3002642ac1c187e900da02fc0b6904902e600c207bc00b0e9603dc1c185fe81ef002c3a581f881db00fc34e80b081a70ecc219844f07ba26ea020c03702120e9c026400b80160104009406180c24032020c0ff008102a67ee825d1f95010602083b3023603b4090819f037e0dec07b83b50b3610340898115016a034c04080a90a1a048c09281e10f6e) (ReplayFast.packedGroup 6 0x42ac01c8027000e091400080b10022006412581908073009c0038245000202c401c81910f6a00e40138007048a0a24147828d00360004058806d00c600747f58f21002603f40cd896300a100e6009802704ae00040038651005207ac0364027800200e43af80070ca200a4013935d0b162202013c0070ca2009c00582550002141c0144039800e19440008f4700fa009c6d180070ca2006c013800100fa44dc7a380390162063c0208145081e4da49ae4041878a002c0164039800202c48dc804120c61b9482f402780360004013803900ce068a01cc027000e19440008683045202ea013c059004e0004003865100fa3d1c75980ba804f0f2400dc0070ca2000400d8029004e09142b540298be21a02013c0770036001c3288027076a00a40a481188053006c01383b52a6e3b042c080cc804f000405880230321006e003835f0002194400d85f10d020a34013922d223d009e03d80a68037001c1af91730229001e003801b004e00a402a80010d1200e404684d908b24c3c29740278002015400d862500ba00a48b894f70311006e02a80290f6a009c02d8001003a1d94054801a80b7009c0148055000e00042188411215643ac22a86892996034c3af84d109ae16e416e82d102164b64293402780020174013805b004e00a402e8411000206641f28986804f00a402e8023082201540038001001210dca7e90eb00ca034c1e284d10136025401380690b6a144416e85570aaa447492b937480d300240c5954e80bb00a402a8033276e0166000818880ab001c05280a1052e17c400086810c9601643af808300aa00b4034845701a101662f88001000e0294340864b0bea037c050829700520024038858300ba0164037806b02350166004817f03163e8c01c80d08053001c00080b1001201dc02c80290be20a5c052868101be17d43258143010601c40bf818b0b0601747d586d91f59020e000875f08ae00ca038c00106ca18fc3b4402980520004768868880b3001c000805900de02ec00080b10016063c016406f800217c414b80a501cd016600380770002002402c875f0ed210f403885f1052e029491280df0c7e01ba038c00100b21da43af800700121a240a284d10136135c26c94cb00e237e429740718b6a1c9c0c2855501e64b6202cc0710106016402ac007000217c414b80a50d02037c02a40778002028403b4083826a01c60008dd5005501be1c6806b865a01ba02fc00101621a7415e86fe80370074009806d000202c400480d50192006ca7c80dc80b3000405d4051800202c4004814b024e24840624017800202c40048017015d006e00080b10012037407d80e50182032200bc09f12420582003c01b21fe005c026806d000e006c009840d0e6a48b40278023005a0e5c00080b100120ecc1dc803d006e042402180f7063e09dc0f687b0809f00b401f8001060602c200dd22d000202c49d28190802300043b440078022187c00d8299000e013c028805f05960b24110806b021a00cc02c832d0631017e000814300bd01ae028801b0532004400082cb0492145c038405f80025144a4482c30d26017c16d803280a3006c14c801100a20b2c08b4069a0ca0b848274051826a013e00d82990022000401c8143008a01c4496851680970004947401b8022006c2b781168037004430f8017000202c400d80d501961a5c000804b00da1bfc05a94770311012e0008ca50562265a00dc039005200460088299002e0132008d3a50022000400d80450ed20004058901d0dca4032023c0010ed20382022c001095e115a008c6251e1608cc0088182807300046cd90ea80530004a3f401b822e03648cc401784b6000405880171e1e0974786862522e23c6c36f8f16802f096c00080b104e6099c7da862522e23f6436f8fd280030004a1880170342013a00bc0012156004c00090ff00da006c34b80290012521444890b3002e00e402281390296235c31a8136808b00e400d8697000243fc036948511321e0c014863504ee008200dc083002a002401e801b00da00dc2028001034200e4010812909de02d40ed87b12166235c0a94039800210c400583b5010e113c1ed803901e605740674039a04a044c061838a80370004005802d0036095c02682ff007d006e00d90ab0001006e0988001801a000400bc08300290006222874300261d8c00d86f70df21acc34b800101a21004211844926661ffc2c29242800311143a180330002011401c4001800211143a1801300660024036801700a100062228743003600cc000857b014653ba022c0330122057404293e88073045c08a815d01f2021200dc009007a00e40d084450e8600cc022804b008e006c0284047872e00cc097814100d101162d484450e86004c20087630846112499987fd0d6642cc37a948b0d2e038c322862300d900e60d084450026100421180d108921ff4859889d0076522c9e780e30d662c0c27d40338066068401c4033834200ca01dc009007900ce3b18023032600cc396803b2132011c0508f3d1aee047c84e806b0cf619dc8d98045098d011e1b3817280771d8c01180b100661cb484c803b0dce17c484e403b80661cb405886df0dca058c87a901a807300240bf818b012d00266598d09017d00060008009016600ea004c001008e0024050809102ee0e2c1f28039007700240bb803a808f)) (q (ReplayFast.packedGroup 5 0x5e8dd8000802b47840004013a32e0002008c5ab0001003e2e78000801b15c4000400b8afe0002004c57d0001001e000800522b6001c275800902164c0494a4009800213ac0859196800f00042d68007232e03a42c64007800216b403980490b19000e8ad80018342000c007803b00021114019801500261ed400840018076000c007800d000202c400c80070026055405681590022248408180b6800f006401d8003001a064c00080b10012002c01280070f6242cc44e80ab1ade4f4405c4007801e00643da806d001600ec003800d002e05640908150802f000c003800d00a209dc00b40038036001c0068193001200740368003001600b40d0803d0856004c010813704be2d72010c0130b36003479c8152803b1ed4007401b8342006600787b5001200340c9818b02fe008c036800101621b8c0099485112222648598783000e00340048277020204da003c00f01b2008486d83e5215a008400d800f000202c400380330eca092c00c4007801e036401090db04460074007800d0326001c00080b100121da4082817f03163ec43738fa8803b003c125801c8043006c000802103110096215842f013900860038001016200843af80608043009c007804d086e1ce400d937901b20fc40108007022603e401283eb22ce20c42774027801e03641f8801b082a001c00080b11baa0eb419384310ebe4ab42dc84610e96014c357808a8047001c7c54021817a003a00dc0b30036003c9db82ad006610e407a93570049006e00793b70035003e007804f01fe044c000875f01ae008401993c50055008600380010162002c0318060803710cc0008198801f17b4027400d821235dc084806d001205ec0068023000202c401f800f00160c0c016400f8002008c04c801b07764f2c022800f0099006e004803d0086109c0008023007e02c4009883d1122103439a8037063e024c3f9802d054a000400d875f01fe1b3c9b3401b800200aa006c0010162008c06d800c802301b42cd840d000e00040588063202e00d436e8e9e801f001c000801104a609442f58143001e08bc0e04011800e000405887ed285e028c9a8817120ae09948304007800e009c14682890012004400d804b008e062c0bf803900820004010807f1f260a3c784802f086e393403686510052111412d801300be01543e387cb0fbe1e34189808905b2015c88f4055843a06ac10b404b8082001c013828d0095011e00080070ca200a40208011004e006c00484370ae614241e58247008e4474a4f40478be200040038651005200e42da843523a2521a01cc0390083001c013828d0036011a01cc007004e0a3402240118072) (q (ReplayFast.packedGroup 3 0x3e003811500f2045c002801b00320202003c007002e003a003c0070062004400a8013021655a2009c0150de2001c2764011800e0082007c007006100360078002800f002c0028007001a004c2ca400d8a2a000a005c003001600448fb40078006003400380250229004e009801b83a2020449140178036005a009c0f90025002600480028017002c00140218042023a007c00f004613e40048005004b09ac000c1d10001008e00480050016008c13581d10031008e08a811300e6137a010c07502de047478a401d80e6151c980400780e6001a007c00f0029000628680008037192c01440198a1a4a22000cd410001) (ReplayFast.packedGroup 1 0x12003400780050006000400f4003801e001400180070016074c079801d09f9)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32433 : (runProg 6 (evenMask 217) (s32433,get4 s32433 0) p32433).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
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
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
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
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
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
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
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
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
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
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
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
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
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
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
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
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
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
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6233 := (m.poolC false [10, 15] [12] 0 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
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
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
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
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h24 h60 h64 h72 h80 h88 h102 h103 h104 h106 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u109 (R u106 (R u102 Z2360 102) 106) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have good : Claims4 f s32433 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3618,(R (R Z7459 u16 16) u80 80),(R u1 Z3 1)⟩,⟨Z830,Z4936,Z830,Z830⟩,⟨(R u29 Z1504 29),Z5469,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2517 113),(R (R Z6309 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z141,Z3850,Z7776,Z141⟩,⟨(R u24 Z1008 24),(R (R (R Z5054 u60 60) u124 124) u126 126),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R Z1787 u39 39),(R (R Z5640 u60 60) u124 124),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R Z2675 u124 124),Z6516,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u103 Z341 103),Z4194,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u24 Z1203 24),Z5193,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2047,(R (R (R Z5860 u60 60) u124 124) u126 126),Z2047,Z2047⟩,⟨Z2942,Z6704,Z2942,Z2942⟩⟩,⟨⟨Z556,Z4471,Z556,Z556⟩,⟨Z1394,Z5328,Z1394,Z1394⟩,⟨(R u106 Z2283 106),(R (R Z6110 u16 16) u80 80),(R u106 Z2283 106),(R u106 Z2283 106)⟩,⟨Z3335,Z7208,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3665,(R (R (R Z7485 u16 16) u64 64) u80 80),(R u65 Z30 65)⟩,⟨Z921,(R (R Z4963 u60 60) u124 124),Z921,Z921⟩,⟨(R u29 Z1556 29),Z5516,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2550 113),(R (R Z6336 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u72 Z184 72),Z3882,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R Z1040 u88 88),Z5084,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1821,Z5662,Z1821,Z1821⟩,⟨(R Z2757 u38 38),Z6558,(R Z2757 u38 38),(R Z2757 u38 38)⟩⟩,⟨⟨(R u65 Z447 65),Z4254,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1260 29),Z5221,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u106 Z2177 106),(R (R Z5972 u16 16) u80 80),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3038,(R (R (R Z6792 u16 16) u64 64) u80 80),Z3038,Z3038⟩⟩,⟨⟨Z579,(R Z4545 u126 126),Z579,Z579⟩,⟨Z1419,Z5358,Z1419,Z1419⟩,⟨(R u45 Z2385 45),Z6156,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3408,Z7323,Z3408,Z3408⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3739,Z7532,(R u65 Z62 65)⟩,⟨Z960,(R (R Z4988 u60 60) u124 124),Z960,Z960⟩,⟨(R u93 Z1594 93),Z5572,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2588 49),Z6380,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R (R Z273 u8 8) u38 38),Z4079,(R (R Z273 u8 8) u38 38),(R (R Z273 u8 8) u38 38)⟩,⟨(R u24 Z1111 24),(R (R Z5112 u60 60) u124 124),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1837,(R Z5715 u126 126),Z1837,Z1837⟩,⟨(R u103 Z2821 103),Z6596,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u106 Z498 106),Z4316,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1328,(R (R Z5255 u60 60) u124 124),Z1328,Z1328⟩,⟨Z2211,Z6024,Z2211,Z2211⟩,⟨(R Z3182 u64 64),(R (R Z6932 u16 16) u80 80),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z615,(R (R Z4699 u60 60) u124 124),Z615,Z615⟩,⟨Z1460,(R (R Z5409 u60 60) u124 124),Z1460,Z1460⟩,⟨Z2440,Z6212,Z2440,Z2440⟩,⟨Z3467,(R (R Z7405 u16 16) u80 80),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3795,Z7718,(R u1 Z99 1)⟩,⟨Z992,Z5017,Z992,Z992⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5594,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2628,Z6428,Z2628,Z2628⟩⟩,⟨⟨(R u102 Z293 102),Z4132,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u24 Z1155 24),(R Z5146 u126 126),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R Z1869 u104 104),(R Z5752 u126 126),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2852,Z6638,Z2852,Z2852⟩⟩,⟨⟨Z530,Z4378,Z530,Z530⟩,⟨Z1359,(R Z5305 u126 126),Z1359,Z1359⟩,⟨Z2242,(R Z6070 u104 104),Z2242,Z2242⟩,⟨(R (R Z3312 u124 124) u126 126),Z7089,(R (R Z3312 u124 124) u126 126),(R (R Z3312 u124 124) u126 126)⟩⟩,⟨⟨Z696,Z4905,Z696,Z696⟩,⟨(R u93 Z1488 93),Z5433,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2494 49),(R Z6262 u104 104),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3559,(R (R Z7435 u16 16) u80 80),Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3633,(R (R (R Z7464 u16 16) u80 80) u104 104),(R u1 Z11 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4946,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1508 29),Z5494,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2522,(R (R Z6314 u16 16) u80 80),Z2522,Z2522⟩⟩,⟨⟨(R Z164 u8 8),Z3857,(R Z7799 u104 104),(R Z164 u8 8)⟩,⟨Z1019,Z5058,Z1019,Z1019⟩,⟨(R u103 Z1796 103),(R Z5645 u126 126),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R Z2679 u124 124),Z6528,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R u103 Z346 103),Z4231,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u24 Z1210 24),Z5203,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R u109 (R u106 Z2110 106) 109),(R Z5864 u126 126),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R (R Z2970 u42 42) u60 60),Z6768,(R (R Z2970 u42 42) u60 60),(R (R Z2970 u42 42) u60 60)⟩⟩,⟨⟨Z560,Z4498,Z560,Z560⟩,⟨Z1406,Z5336,Z1406,Z1406⟩,⟨(R u45 Z2312 45),Z6120,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3352,(R (R (R Z7299 u16 16) u80 80) u104 104),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z35,Z3690,Z7490,Z35⟩,⟨Z927,Z4968,Z927,Z927⟩,⟨(R u29 Z1566 29),Z5526,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2554 113),(R (R Z6343 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z191,(R (R Z3963 u60 60) u124 124),Z191,Z191⟩,⟨(R u29 Z1050 29),Z5088,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1825,Z5693,Z1825,Z1825⟩,⟨(R u102 Z2772 102),(R Z6566 u64 64),(R u102 Z2772 102),(R u102 Z2772 102)⟩⟩,⟨⟨Z471,Z4262,Z471,Z471⟩,⟨(R u93 Z1286 93),(R (R Z5232 u60 60) u124 124),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R u106 Z2184 106) u110 110),Z5980,(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,⟨(R Z3046 u124 124),Z6839,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4577 u60 60) u124 124),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1430,(R (R Z5370 u60 60) u124 124),Z1430,Z1430⟩,⟨(R u45 Z2398 45),Z6172,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3427,(R (R Z7376 u64 64) u104 104),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3759,Z7550,(R u65 Z66 65)⟩,⟨Z969,Z4998,Z969,Z969⟩,⟨(R (R Z1629 u16 16) u64 64),Z5577,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨Z2600,Z6392,Z2600,Z2600⟩⟩,⟨⟨Z281,Z4106,Z281,Z281⟩,⟨Z1139,Z5121,Z1139,Z1139⟩,⟨Z1847,(R (R Z5740 u60 60) u124 124),Z1847,Z1847⟩,⟨(R u103 Z2830 103),(R Z6604 u104 104),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z502,Z4322,Z502,Z502⟩,⟨Z1344,(R (R Z5265 u60 60) u124 124),Z1344,Z1344⟩,⟨Z2222,(R (R Z6042 u16 16) u80 80),Z2222,Z2222⟩,⟨Z3237,(R (R Z7053 u16 16) u80 80),Z3237,Z3237⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4712 u60 60) u124 124),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R Z1465 u124 124),(R Z5413 u126 126),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6224,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3493,(R (R Z7409 u16 16) u80 80),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3816,(R Z7733 u104 104),(R u1 Z103 1)⟩,⟨(R u24 Z996 24),Z5042,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1712,Z5602,Z1712,Z1712⟩,⟨(R Z2649 u60 60),Z6438,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R Z321 u8 8),Z4167,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1186,Z5179,Z1186,Z1186⟩,⟨(R (R (R u102 (R Z1971 u101 101) 102) u104 104) u110 110),(R (R Z5780 u60 60) u124 124),(R (R (R u102 (R Z1971 u101 101) 102) u104 104) u110 110),(R (R (R u102 (R Z1971 u101 101) 102) u104 104) u110 110)⟩,⟨(R Z2861 u64 64),Z6656,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z541,(R (R Z4410 u60 60) u124 124),Z541,Z541⟩,⟨Z1368,Z5309,Z1368,Z1368⟩,⟨Z2260,Z6078,Z2260,Z2260⟩,⟨(R (R Z3316 u124 124) u126 126),(R Z7148 u104 104),(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩,⟨⟨(R Z722 u110 110),Z4915,(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R u93 Z1492 93),(R Z5441 u126 126),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2505 49),Z6276,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3574,(R (R Z7442 u16 16) u80 80),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3641,(R (R Z7472 u16 16) u80 80),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4951,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1528 93),(R (R Z5500 u60 60) u124 124),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2526 49),(R (R Z6321 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u72 Z172 72),Z3873,(R Z7803 u104 104),(R u72 Z172 72)⟩,⟨Z1029,Z5068,Z1029,Z1029⟩,⟨Z1800,Z5649,Z1800,Z1800⟩,⟨(R u113 Z2708 113),(R Z6540 u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),(R (R Z4242 u60 60) u124 124),(R (R (R u72 Z402 72) u88 88) u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨(R u24 Z1219 24),Z5207,(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨(R u109 Z2122 109),(R (R (R Z5869 u60 60) u124 124) u126 126),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R Z2994 u124 124) u126 126),(R (R Z6782 u16 16) u80 80),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨Z564,(R (R Z4504 u60 60) u124 124),Z564,Z564⟩,⟨Z1410,Z5342,Z1410,Z1410⟩,⟨(R u109 Z2323 109),Z6136,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3372,Z7307,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3722,Z7495,(R u1 Z39 1)⟩,⟨Z933,(R (R Z4976 u60 60) u124 124),Z933,Z933⟩,⟨(R u93 Z1580 93),Z5537,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2558 113),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4056,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1077 93),Z5098,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1829,Z5697,Z1829,Z1829⟩,⟨(R Z2782 u126 126),Z6576,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z486,Z4294,Z486,Z486⟩,⟨(R u93 Z1299 93),Z5242,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2189,Z5996,Z2189,Z2189⟩,⟨(R Z3050 u124 124),(R Z6848 u104 104),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z600,(R Z4584 u126 126),Z600,Z600⟩,⟨Z1442,(R (R Z5379 u60 60) u124 124),Z1442,Z1442⟩,⟨(R u109 Z2412 109),Z6182,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3451,(R Z7387 u64 64),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3763,Z7590,(R u65 Z70 65)⟩,⟨Z983,Z5002,Z983,Z983⟩,⟨(R Z1654 u88 88),(R (R Z5581 u60 60) u124 124),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2605 113),Z6412,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u72 Z285 72),(R (R Z4112 u60 60) u124 124),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R Z1144 u88 88),Z5126,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1854,(R (R Z5744 u60 60) u124 124),Z1854,Z1854⟩,⟨Z2835,(R Z6614 u104 104),Z2835,Z2835⟩⟩,⟨⟨Z506,Z4353,Z506,Z506⟩,⟨Z1351,(R (R Z5274 u60 60) u124 124),Z1351,Z1351⟩,⟨Z2234,Z6050,Z2234,Z2234⟩,⟨Z3260,(R (R Z7075 u16 16) u80 80),Z3260,Z3260⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R (R Z4724 u60 60) u124 124) u126 126),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1473 29),(R Z5417 u126 126),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R (R Z2483 u80 80) u104 104) u110 110),(R (R Z6236 u16 16) u80 80),(R (R (R Z2483 u80 80) u104 104) u110 110),(R (R (R Z2483 u80 80) u104 104) u110 110)⟩,⟨Z3500,(R (R Z7414 u16 16) u80 80),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3824,(R Z7742 u104 104),(R u65 Z117 65)⟩,⟨(R u24 Z1000 24),Z5046,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R Z1736 u42 42),Z5607,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R Z2653 u60 60),(R Z6448 u64 64),(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨(R u72 Z329 72),(R (R Z4179 u60 60) u124 124),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1193,Z5183,Z1193,Z1193⟩,⟨(R (R u102 (R Z1975 u101 101) 102) u110 110),(R Z5788 u126 126),(R (R u102 (R Z1975 u101 101) 102) u110 110),(R (R u102 (R Z1975 u101 101) 102) u110 110)⟩,⟨Z2877,Z6668,Z2877,Z2877⟩⟩,⟨⟨Z545,Z4446,Z545,Z545⟩,⟨Z1380,Z5313,Z1380,Z1380⟩,⟨(R u106 Z2269 106),Z6088,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3320,(R (R Z7189 u16 16) u80 80),Z3320,Z3320⟩⟩,⟨⟨(R Z747 u16 16),Z4920,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1496 93),(R (R Z5451 u60 60) u124 124),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2509 113),(R (R Z6293 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3585,(R (R Z7446 u16 16) u80 80),Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3647,(R (R Z7480 u16 16) u80 80),(R u65 Z26 65)⟩,⟨Z905,Z4956,Z905,Z905⟩,⟨(R u93 Z1534 93),Z5505,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2530 49),(R (R Z6328 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u72 Z179 72),Z3878,(R (R Z7817 u64 64) u104 104),(R u72 Z179 72)⟩,⟨(R Z1036 u88 88),Z5073,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1815,Z5653,Z1815,Z1815⟩,⟨Z2736,Z6548,Z2736,Z2736⟩⟩,⟨⟨(R u1 Z408 1),(R Z4247 u126 126),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u24 (R Z1226 u8 8) 24),Z5212,(R u24 (R Z1226 u8 8) 24),(R u24 (R Z1226 u8 8) 24)⟩,⟨(R u106 Z2170 106),Z5960,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z3018,(R (R Z6787 u16 16) u80 80),Z3018,Z3018⟩⟩,⟨⟨Z569,Z4538,Z569,Z569⟩,⟨Z1414,Z5351,Z1414,Z1414⟩,⟨(R u45 Z2333 45),Z6144,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3382,Z7314,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3729,Z7516,(R u1 Z43 1)⟩,⟨Z943,Z4981,Z943,Z943⟩,⟨(R u93 Z1590 93),Z5545,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2578 49),Z6362,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z4074,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u24 Z1099 24),Z5104,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1833,(R (R (R Z5705 u60 60) u124 124) u126 126),Z1833,Z1833⟩,⟨(R Z2810 u39 39),Z6586,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u106 Z492 106),(R Z4306 u126 126),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1321,Z5246,Z1321,Z1321⟩,⟨Z2198,Z6008,Z2198,Z2198⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6863,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z611,(R (R Z4683 u60 60) u124 124),Z611,Z611⟩,⟨Z1450,Z5404,Z1450,Z1450⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6196,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3460,(R (R Z7401 u16 16) u80 80),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3774,(R Z7622 u64 64),(R u1 Z89 1)⟩,⟨Z988,(R (R Z5009 u60 60) u124 124),Z988,Z988⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z5586 u126 126),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2615 113),(R Z6420 u104 104),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u102 (R u72 Z289 72) 102),Z4117,(R u102 (R u72 Z289 72) 102),(R u102 (R u72 Z289 72) 102)⟩,⟨Z1148,(R Z5136 u126 126),Z1148,Z1148⟩,⟨Z1864,(R Z5748 u126 126),Z1864,Z1864⟩,⟨(R u24 Z2844 24),(R (R Z6628 u64 64) u104 104),(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨Z519,(R (R Z4360 u60 60) u124 124),Z519,Z519⟩,⟨Z1355,(R Z5301 u126 126),Z1355,Z1355⟩,⟨Z2238,Z6062,Z2238,Z2238⟩,⟨Z3299,Z7084,Z3299,Z3299⟩⟩,⟨⟨Z689,(R Z4730 u126 126),Z689,Z689⟩,⟨(R u93 Z1484 93),Z5427,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2490 49),Z6254,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3506,(R (R Z7419 u16 16) u80 80),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3842,Z7750,(R u65 Z127 65)⟩,⟨Z1004,Z5050,Z1004,Z1004⟩,⟨(R u106 (R u102 Z1755 102) 106),(R Z5615 u126 126),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨Z2664,(R Z6504 u104 104),Z2664,Z2664⟩⟩,⟨⟨(R u103 (R u72 Z333 72) 103),(R Z4184 u126 126),(R u103 (R u72 Z333 72) 103),(R u103 (R u72 Z333 72) 103)⟩,⟨(R Z1198 u88 88),Z5189,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R (R u103 (R Z2025 u101 101) 103) u104 104),Z5856,(R (R u103 (R Z2025 u101 101) 103) u104 104),(R (R u103 (R Z2025 u101 101) 103) u104 104)⟩,⟨(R (R Z2892 u88 88) u104 104),Z6692,(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨Z550,(R Z4463 u126 126),Z550,Z550⟩,⟨Z1386,Z5323,Z1386,Z1386⟩,⟨Z2275,Z6096,Z2275,Z2275⟩,⟨Z3328,(R (R Z7197 u16 16) u80 80),Z3328,Z3328⟩⟩,⟨⟨(R Z772 u80 80),Z4931,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1500,(R (R Z5461 u60 60) u124 124),Z1500,Z1500⟩,⟨(R u113 Z2513 113),(R (R Z6298 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3596,(R (R (R Z7453 u16 16) u80 80) u104 104),Z3596,Z3596⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3619,(R (R (R Z7460 u16 16) u64 64) u80 80),(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4939,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1505 29),(R (R Z5470 u60 60) u124 124),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2518 113),(R (R Z6310 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z161,Z3854,(R Z7781 u64 64),Z161⟩,⟨Z1009,(R (R Z5055 u60 60) u124 124),Z1009,Z1009⟩,⟨(R Z1788 u39 39),(R Z5641 u126 126),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R Z2676 u124 124),Z6518,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R u103 Z342 103),Z4206,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u24 Z1205 24),Z5194,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R (R (R Z2053 u8 8) u38 38) u39 39),(R (R Z5861 u60 60) u124 124),(R (R (R Z2053 u8 8) u38 38) u39 39),(R (R (R Z2053 u8 8) u38 38) u39 39)⟩,⟨Z2946,(R Z6712 u64 64),Z2946,Z2946⟩⟩,⟨⟨Z557,Z4474,Z557,Z557⟩,⟨Z1395,Z5329,Z1395,Z1395⟩,⟨(R Z2293 u124 124),(R (R Z6112 u16 16) u80 80),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3337,(R (R Z7293 u16 16) u80 80),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3668,(R (R Z7486 u16 16) u80 80),(R u65 Z31 65)⟩,⟨Z922,(R Z4964 u126 126),Z922,Z922⟩,⟨(R u29 Z1557 29),(R (R Z5518 u60 60) u124 124),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2551 113),(R (R Z6340 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u72 Z185 72),Z3883,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R Z1041 u88 88),(R (R Z5085 u60 60) u124 124),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1822,Z5666,Z1822,Z1822⟩,⟨(R u102 Z2763 102),Z6560,(R u102 Z2763 102),(R u102 Z2763 102)⟩⟩,⟨⟨Z455,Z4256,Z455,Z455⟩,⟨(R u29 Z1261 29),Z5224,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u106 Z2178 106),Z5974,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z3042,Z6809,Z3042,Z3042⟩⟩,⟨⟨Z580,(R Z4547 u126 126),Z580,Z580⟩,⟨Z1424,(R (R Z5360 u60 60) u124 124),Z1424,Z1424⟩,⟨(R u45 Z2386 45),Z6160,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3413,Z7346,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3741,Z7533,(R u65 Z63 65)⟩,⟨Z962,(R Z4989 u126 126),Z962,Z962⟩,⟨(R u93 Z1595 93),Z5573,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2589 49),Z6384,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u72 Z275 72),Z4082,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1128,(R Z5113 u126 126),Z1128,Z1128⟩,⟨Z1838,Z5716,Z1838,Z1838⟩,⟨Z2822,(R Z6598 u64 64),Z2822,Z2822⟩⟩,⟨⟨Z499,Z4317,Z499,Z499⟩,⟨Z1329,Z5258,Z1329,Z1329⟩,⟨Z2212,(R Z6026 u64 64),Z2212,Z2212⟩,⟨Z3211,(R (R Z6941 u16 16) u80 80),Z3211,Z3211⟩⟩,⟨⟨(R Z616 u80 80),(R (R Z4700 u60 60) u124 124),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R Z1462 u124 124),(R Z5410 u126 126),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R Z2456 u64 64),Z6216,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3488,(R (R Z7406 u16 16) u80 80),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3797,(R Z7726 u64 64),(R u1 Z100 1)⟩,⟨Z993,(R (R Z5018 u60 60) u124 124),Z993,Z993⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5595 u60 60) u124 124),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2640,Z6432,Z2640,Z2640⟩⟩,⟨⟨Z300,Z4134,Z300,Z300⟩,⟨(R u24 Z1158 24),(R (R Z5154 u60 60) u124 124),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R Z1870 u104 104),Z5775,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u24 Z2853 24),Z6640,(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨Z531,Z4382,Z531,Z531⟩,⟨Z1360,Z5306,Z1360,Z1360⟩,⟨Z2247,(R Z6072 u104 104),Z2247,Z2247⟩,⟨(R (R Z3313 u124 124) u126 126),Z7091,(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩,⟨⟨(R (R Z719 u80 80) u110 110),Z4907,(R (R Z719 u80 80) u110 110),(R (R Z719 u80 80) u110 110)⟩,⟨(R u93 Z1489 93),Z5438,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2496 49),(R Z6264 u104 104),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3563,(R (R (R Z7436 u16 16) u80 80) u104 104),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3635,(R (R (R Z7466 u16 16) u80 80) u104 104),(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4947,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1509 29),(R (R Z5496 u60 60) u124 124),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2523 49),(R (R Z6316 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z165,Z3861,(R Z7800 u104 104),Z165⟩,⟨Z1023,Z5059,Z1023,Z1023⟩,⟨(R u103 Z1797 103),Z5646,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R Z2680 u124 124),Z6534,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R u72 Z380 72),Z4234,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u24 Z1212 24),Z5204,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u109 (R u106 Z2115 106) 109),(R (R (R Z5866 u60 60) u124 124) u126 126),(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨(R (R Z2972 u42 42) u60 60),Z6770,(R (R Z2972 u42 42) u60 60),(R (R Z2972 u42 42) u60 60)⟩⟩,⟨⟨Z561,(R (R Z4501 u60 60) u124 124),Z561,Z561⟩,⟨Z1407,(R (R Z5337 u60 60) u124 124),Z1407,Z1407⟩,⟨(R u109 Z2318 109),Z6128,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3353,(R (R Z7301 u16 16) u80 80),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3691,Z7491,(R u1 Z36 1)⟩,⟨Z930,Z4973,Z930,Z930⟩,⟨(R u29 Z1567 29),(R (R Z5529 u60 60) u124 124),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2555 113),(R (R Z6344 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z194,Z4052,Z194,Z194⟩,⟨(R u29 Z1051 29),Z5089,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1826,Z5694,Z1826,Z1826⟩,⟨Z2773,(R Z6570 u104 104),Z2773,Z2773⟩⟩,⟨⟨Z476,Z4263,Z476,Z476⟩,⟨(R u93 Z1287 93),Z5234,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R u106 Z2185 106) u110 110),Z5988,(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,⟨(R Z3047 u124 124),(R Z6840 u104 104),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z593,(R (R Z4578 u60 60) u124 124),Z593,Z593⟩,⟨(R Z1437 u60 60),Z5372,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u109 Z2409 109),(R (R Z6173 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3430,Z7378,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3760,Z7552,(R u65 Z67 65)⟩,⟨Z970,(R (R Z4999 u60 60) u124 124),Z970,Z970⟩,⟨Z1639,(R (R Z5578 u60 60) u124 124),Z1639,Z1639⟩,⟨(R u113 Z2602 113),(R Z6398 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u102 Z282 102),(R (R Z4109 u60 60) u124 124),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1140,Z5123,Z1140,Z1140⟩,⟨Z1848,(R Z5741 u126 126),Z1848,Z1848⟩,⟨Z2831,(R Z6606 u104 104),Z2831,Z2831⟩⟩,⟨⟨(R u106 Z503 106),Z4325,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1347,(R Z5266 u126 126),Z1347,Z1347⟩,⟨Z2223,(R (R Z6044 u16 16) u80 80),Z2223,Z2223⟩,⟨Z3242,Z7054,Z3242,Z3242⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z4714 u126 126),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1468 29),Z5414,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6228,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3495,(R (R (R Z7410 u16 16) u64 64) u80 80),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3818,Z7734,(R u1 Z104 1)⟩,⟨Z997,Z5043,Z997,Z997⟩,⟨(R (R Z1733 u38 38) u42 42),Z5603,(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨(R Z2650 u60 60),Z6440,(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z4168,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1187,(R (R Z5180 u60 60) u124 124),Z1187,Z1187⟩,⟨(R (R (R u102 (R Z1972 u101 101) 102) u104 104) u110 110),(R (R Z5783 u60 60) u124 124),(R (R (R u102 (R Z1972 u101 101) 102) u104 104) u110 110),(R (R (R u102 (R Z1972 u101 101) 102) u104 104) u110 110)⟩,⟨Z2867,Z6658,Z2867,Z2867⟩⟩,⟨⟨Z542,(R Z4414 u126 126),Z542,Z542⟩,⟨Z1369,(R (R (R Z5310 u60 60) u124 124) u126 126),Z1369,Z1369⟩,⟨(R (R Z2263 u42 42) u60 60),Z6080,(R (R Z2263 u42 42) u60 60),(R (R Z2263 u42 42) u60 60)⟩,⟨Z3317,Z7174,Z3317,Z3317⟩⟩,⟨⟨Z724,Z4917,Z724,Z724⟩,⟨(R u93 Z1493 93),Z5442,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2506 113),Z6280,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3575,(R (R (R Z7443 u16 16) u64 64) u80 80),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3642,(R (R (R Z7473 u16 16) u64 64) u80 80),(R u65 Z22 65)⟩,⟨Z883,Z4952,Z883,Z883⟩,⟨(R u93 Z1529 93),Z5502,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2527 49),(R (R Z6322 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u72 Z173 72),Z3874,(R Z7804 u104 104),(R u72 Z173 72)⟩,⟨Z1030,Z5069,Z1030,Z1030⟩,⟨(R u103 Z1808 103),(R (R (R Z5650 u60 60) u124 124) u126 126),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2714 113),Z6542,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R (R (R u72 Z403 72) u80 80) u88 88) u104 104),(R (R Z4243 u60 60) u124 124),(R (R (R (R u72 Z403 72) u80 80) u88 88) u104 104),(R (R (R (R u72 Z403 72) u80 80) u88 88) u104 104)⟩,⟨(R u24 (R Z1222 u8 8) 24),Z5208,(R u24 (R Z1222 u8 8) 24),(R u24 (R Z1222 u8 8) 24)⟩,⟨(R u109 Z2128 109),(R (R Z5870 u60 60) u124 124),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2999,(R (R Z6783 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨Z565,(R Z4506 u126 126),Z565,Z565⟩,⟨Z1411,Z5346,Z1411,Z1411⟩,⟨(R u109 Z2324 109),(R Z6138 u104 104),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3373,Z7309,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3724,(R Z7500 u64 64),(R u1 Z40 1)⟩,⟨Z934,(R Z4977 u126 126),Z934,Z934⟩,⟨(R u93 Z1581 93),Z5538,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2575,Z6350,Z2575,Z2575⟩⟩,⟨⟨(R Z244 u101 101),Z4062,(R Z244 u101 101),(R Z244 u101 101)⟩,⟨(R u93 Z1082 93),(R (R Z5099 u60 60) u124 124),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1830,Z5698,Z1830,Z1830⟩,⟨Z2787,Z6578,Z2787,Z2787⟩⟩,⟨⟨Z488,Z4298,Z488,Z488⟩,⟨Z1307,Z5243,Z1307,Z1307⟩,⟨Z2191,(R Z5998 u104 104),Z2191,Z2191⟩,⟨Z3051,Z6849,Z3051,Z3051⟩⟩,⟨⟨Z601,Z4588,Z601,Z601⟩,⟨Z1444,(R Z5380 u126 126),Z1444,Z1444⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6184,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3452,(R Z7397 u64 64),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3764,(R Z7605 u104 104),(R u65 Z71 65)⟩,⟨Z984,Z5006,Z984,Z984⟩,⟨(R Z1655 u80 80),(R Z5582 u126 126),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2612 113),Z6414,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u102 (R u72 Z286 72) 102),(R Z4114 u126 126),(R u102 (R u72 Z286 72) 102),(R u102 (R u72 Z286 72) 102)⟩,⟨(R Z1145 u88 88),Z5127,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1858,(R Z5745 u126 126),Z1858,Z1858⟩,⟨Z2840,(R Z6616 u104 104),Z2840,Z2840⟩⟩,⟨⟨Z512,Z4354,Z512,Z512⟩,⟨Z1352,(R Z5275 u126 126),Z1352,Z1352⟩,⟨Z2235,Z6052,Z2235,Z2235⟩,⟨Z3261,(R (R Z7077 u16 16) u80 80),Z3261,Z3261⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4726 u60 60) u124 124),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1475 29),Z5420,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R (R Z2484 u80 80) u110 110),Z6242,(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩,⟨Z3501,(R (R (R Z7415 u16 16) u80 80) u104 104),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3825,(R (R Z7747 u64 64) u104 104),(R u65 Z118 65)⟩,⟨(R u24 Z1001 24),Z5047,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u106 (R u102 Z1749 102) 106),Z5611,(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨(R Z2654 u60 60),Z6494,(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨(R u103 (R u72 Z330 72) 103),(R (R Z4180 u60 60) u124 124),(R u103 (R u72 Z330 72) 103),(R u103 (R u72 Z330 72) 103)⟩,⟨(R Z1195 u88 88),(R (R Z5184 u60 60) u124 124),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u103 Z2021 103),Z5853,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R (R Z2889 u88 88) u104 104),Z6676,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨Z546,(R (R Z4458 u60 60) u124 124),Z546,Z546⟩,⟨Z1381,Z5314,Z1381,Z1381⟩,⟨(R u106 Z2270 106),Z6090,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3321,(R (R Z7191 u16 16) u80 80),Z3321,Z3321⟩⟩,⟨⟨(R Z748 u16 16),Z4924,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1497 93),(R Z5452 u126 126),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2510 113),(R (R Z6294 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3589,(R (R Z7447 u16 16) u80 80),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3649,(R (R Z7481 u16 16) u80 80),(R u65 Z27 65)⟩,⟨Z906,Z4960,Z906,Z906⟩,⟨Z1553,(R (R (R Z5506 u60 60) u124 124) u126 126),Z1553,Z1553⟩,⟨(R u49 Z2531 49),(R (R Z6330 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u72 Z180 72),Z3879,Z7833,(R u72 Z180 72)⟩,⟨(R Z1037 u88 88),Z5077,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1818,Z5659,Z1818,Z1818⟩,⟨Z2745,Z6552,Z2745,Z2745⟩⟩,⟨⟨(R u1 Z414 1),(R Z4248 u126 126),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u24 (R Z1227 u8 8) 24),Z5217,(R u24 (R Z1227 u8 8) 24),(R u24 (R Z1227 u8 8) 24)⟩,⟨(R u106 Z2171 106),Z5964,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R Z3023 u60 60),(R (R Z6789 u16 16) u80 80),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z573,(R (R Z4542 u60 60) u124 124),Z573,Z573⟩,⟨Z1415,Z5352,Z1415,Z1415⟩,⟨(R u45 Z2339 45),Z6146,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3384,Z7316,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3732,Z7517,(R u1 Z44 1)⟩,⟨Z957,Z4985,Z957,Z957⟩,⟨(R u93 Z1591 93),Z5547,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2579 49),Z6368,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z4075,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1105,Z5105,Z1105,Z1105⟩,⟨Z1834,(R (R Z5706 u60 60) u124 124),Z1834,Z1834⟩,⟨(R Z2812 u39 39),Z6588,(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨(R u106 Z495 106),Z4310,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1322,Z5248,Z1322,Z1322⟩,⟨Z2199,Z6012,Z2199,Z2199⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6873 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4684 u60 60) u124 124),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1451,(R (R Z5405 u60 60) u124 124),Z1451,Z1451⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6200,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3462,(R (R Z7402 u16 16) u80 80),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3787,Z7690,(R u1 Z90 1)⟩,⟨Z989,(R Z5010 u126 126),Z989,Z989⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5587,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2616 113),Z6422,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z290,Z4122,Z290,Z290⟩,⟨(R u24 Z1149 24),Z5137,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R Z1865 u104 104),Z5749,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2846,Z6630,Z2846,Z2846⟩⟩,⟨⟨Z522,(R Z4361 u126 126),Z522,Z522⟩,⟨Z1356,Z5302,Z1356,Z1356⟩,⟨Z2239,Z6064,Z2239,Z2239⟩,⟨Z3300,Z7085,Z3300,Z3300⟩⟩,⟨⟨(R Z692 u16 16),(R Z4731 u126 126),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1485 93),(R (R Z5428 u60 60) u124 124),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2491 49),Z6256,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3545,(R (R Z7421 u16 16) u80 80),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3843,(R Z7753 u64 64),(R u65 Z128 65)⟩,⟨Z1005,(R (R Z5051 u60 60) u124 124),Z1005,Z1005⟩,⟨(R u106 (R u102 Z1756 102) 106),Z5616,(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨Z2667,Z6508,Z2667,Z2667⟩⟩,⟨⟨(R u72 Z334 72),Z4186,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R Z1199 u88 88),(R (R (R Z5190 u60 60) u124 124) u126 126),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R (R u103 (R Z2026 u101 101) 103) u104 104),(R (R Z5857 u60 60) u124 124),(R (R u103 (R Z2026 u101 101) 103) u104 104),(R (R u103 (R Z2026 u101 101) 103) u104 104)⟩,⟨(R u49 Z2895 49),Z6694,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z551,Z4465,Z551,Z551⟩,⟨Z1388,(R (R Z5324 u60 60) u124 124),Z1388,Z1388⟩,⟨Z2277,(R Z6098 u64 64),Z2277,Z2277⟩,⟨Z3329,(R (R Z7198 u16 16) u80 80),Z3329,Z3329⟩⟩,⟨⟨(R Z773 u80 80),Z4932,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1501 29),(R Z5462 u126 126),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2514 113),(R (R Z6300 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3613,(R (R Z7454 u16 16) u80 80),Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3620,(R (R (R Z7461 u16 16) u80 80) u104 104),(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4941,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1506 29),(R Z5471 u126 126),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2519 113),(R (R Z6312 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z162 u8 8),Z3855,(R Z7797 u104 104),(R Z162 u8 8)⟩,⟨Z1017,(R Z5056 u126 126),Z1017,Z1017⟩,⟨Z1789,Z5642,Z1789,Z1789⟩,⟨Z2677,Z6520,Z2677,Z2677⟩⟩,⟨⟨(R u103 Z344 103),Z4211,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u24 Z1206 24),Z5197,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R (R (R Z2054 u8 8) u38 38) u39 39),(R Z5862 u126 126),(R (R (R Z2054 u8 8) u38 38) u39 39),(R (R (R Z2054 u8 8) u38 38) u39 39)⟩,⟨Z2953,(R (R Z6749 u16 16) u80 80),Z2953,Z2953⟩⟩,⟨⟨Z558,Z4476,Z558,Z558⟩,⟨Z1396,Z5330,Z1396,Z1396⟩,⟨(R u45 Z2297 45),Z6114,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3339,(R (R Z7296 u16 16) u80 80),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3670,(R (R (R Z7487 u16 16) u64 64) u80 80),(R u65 Z32 65)⟩,⟨Z923,Z4965,Z923,Z923⟩,⟨(R u29 Z1564 29),Z5521,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2552 113),(R (R Z6341 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u72 Z186 72),Z3885,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1042,(R Z5086 u126 126),Z1042,Z1042⟩,⟨Z1823,Z5668,Z1823,Z1823⟩,⟨Z2764,Z6562,Z2764,Z2764⟩⟩,⟨⟨Z459,Z4258,Z459,Z459⟩,⟨Z1278,Z5230,Z1278,Z1278⟩,⟨(R u106 Z2182 106),Z5976,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3043,Z6812,Z3043,Z3043⟩⟩,⟨⟨Z581,(R Z4548 u126 126),Z581,Z581⟩,⟨Z1425,Z5367,Z1425,Z1425⟩,⟨(R u45 Z2394 45),Z6162,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3417,Z7347,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3756,Z7534,(R u65 Z64 65)⟩,⟨Z967,Z4990,Z967,Z967⟩,⟨Z1606,(R (R Z5574 u60 60) u124 124),Z1606,Z1606⟩,⟨(R u49 Z2590 49),Z6386,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u72 Z276 72),Z4083,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1131,Z5114,Z1131,Z1131⟩,⟨Z1844,Z5738,Z1844,Z1844⟩,⟨(R u103 Z2823 103),(R Z6600 u64 64),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u106 Z500 106),Z4318,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1335,Z5263,Z1335,Z1335⟩,⟨Z2217,Z6034,Z2217,Z2217⟩,⟨(R Z3234 u64 64),(R (R Z6944 u16 16) u80 80),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z617 u80 80),(R Z4702 u126 126),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R Z1463 u124 124),Z5411,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R Z2457 u16 16),Z6218,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3489,(R (R Z7407 u16 16) u80 80),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3799,(R Z7729 u64 64),(R u1 Z101 1)⟩,⟨(R u24 Z994 24),(R Z5019 u126 126),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5597,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2644,Z6434,Z2644,Z2644⟩⟩,⟨⟨Z314,Z4143,Z314,Z314⟩,⟨Z1160,(R Z5155 u126 126),Z1160,Z1160⟩,⟨(R (R Z1894 u38 38) u39 39),(R (R Z5776 u60 60) u124 124),(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,⟨(R u24 Z2856 24),Z6644,(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨Z536,Z4402,Z536,Z536⟩,⟨Z1362,(R (R Z5307 u60 60) u124 124),Z1362,Z1362⟩,⟨Z2249,Z6074,Z2249,Z2249⟩,⟨(R Z3314 u126 126),Z7092,(R Z3314 u126 126),(R Z3314 u126 126)⟩⟩,⟨⟨(R (R Z720 u80 80) u110 110),Z4908,(R (R Z720 u80 80) u110 110),(R (R Z720 u80 80) u110 110)⟩,⟨(R u93 Z1490 93),Z5439,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2497 49),Z6268,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3564,(R (R Z7438 u16 16) u80 80),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3637,(R (R (R (R Z7467 u16 16) u64 64) u80 80) u104 104),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4949 u60 60) u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1510 29),(R Z5497 u126 126),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2524 49),(R (R (R Z6318 u16 16) u80 80) u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z166 u8 8),Z3866,(R Z7801 u104 104),(R Z166 u8 8)⟩,⟨Z1024,Z5061,Z1024,Z1024⟩,⟨(R u103 Z1798 103),(R (R Z5647 u60 60) u124 124),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2682 49),Z6536,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),Z4238,(R (R (R u72 Z400 72) u80 80) u88 88),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨(R u24 Z1214 24),(R (R Z5205 u60 60) u124 124),(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨(R u109 (R u106 Z2116 106) 109),(R (R Z5867 u60 60) u124 124),(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R u106 Z2982 106),(R (R Z6779 u16 16) u80 80),(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨Z562,(R (R Z4502 u60 60) u124 124),Z562,Z562⟩,⟨Z1408,Z5339,Z1408,Z1408⟩,⟨(R u109 Z2320 109),Z6130,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3357,(R (R Z7305 u16 16) u80 80),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3718,Z7492,(R u1 Z37 1)⟩,⟨Z931,Z4974,Z931,Z931⟩,⟨(R u29 Z1568 29),Z5532,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2556 113),(R (R (R Z6345 u16 16) u64 64) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4054,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1070 93),Z5090,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1827,(R (R Z5695 u60 60) u124 124),Z1827,Z1827⟩,⟨(R u102 Z2776 102),(R Z6572 u104 104),(R u102 Z2776 102),(R u102 Z2776 102)⟩⟩,⟨⟨(R Z481 u42 42),Z4274,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R u93 Z1292 93),Z5236,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R u106 Z2187 106) u110 110),Z5990,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R Z3048 u124 124),Z6841,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨Z594,(R (R Z4579 u60 60) u124 124),Z594,Z594⟩,⟨Z1440,Z5376,Z1440,Z1440⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z6174 u16 16) u80 80),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3434,Z7379,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3761,Z7582,(R u65 Z68 65)⟩,⟨Z979,(R Z5000 u126 126),Z979,Z979⟩,⟨Z1645,(R Z5579 u126 126),Z1645,Z1645⟩,⟨(R u113 Z2603 113),Z6408,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u102 Z283 102),(R (R Z4110 u60 60) u124 124),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R Z1142 u88 88),(R (R Z5124 u60 60) u124 124),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1852,Z5742,Z1852,Z1852⟩,⟨(R u103 Z2832 103),(R Z6608 u104 104),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u106 Z504 106),Z4326,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1348,Z5267,Z1348,Z1348⟩,⟨Z2224,Z6046,Z2224,Z2224⟩,⟨Z3258,(R (R Z7068 u16 16) u80 80),Z3258,Z3258⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R (R Z4722 u60 60) u124 124) u126 126),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1471 29),(R (R (R Z5415 u60 60) u124 124) u126 126),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R Z6233 u16 16) u80 80),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3496,(R (R Z7412 u16 16) u80 80),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3821,(R Z7740 u64 64),(R u65 Z115 65)⟩,⟨Z998,(R (R Z5044 u60 60) u124 124),Z998,Z998⟩,⟨(R (R Z1734 u38 38) u42 42),(R (R Z5605 u60 60) u124 124),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨Z2651,Z6442,Z2651,Z2651⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z4176,(R (R Z325 u8 8) u39 39),(R (R Z325 u8 8) u39 39)⟩,⟨Z1191,(R Z5181 u126 126),Z1191,Z1191⟩,⟨(R (R u102 (R Z1973 u101 101) 102) u104 104),(R (R (R Z5786 u60 60) u124 124) u126 126),(R (R u102 (R Z1973 u101 101) 102) u104 104),(R (R u102 (R Z1973 u101 101) 102) u104 104)⟩,⟨Z2868,Z6660,Z2868,Z2868⟩⟩,⟨⟨Z543,Z4422,Z543,Z543⟩,⟨Z1370,(R (R Z5311 u60 60) u124 124),Z1370,Z1370⟩,⟨(R (R Z2266 u42 42) u60 60),Z6084,(R (R Z2266 u42 42) u60 60),(R (R Z2266 u42 42) u60 60)⟩,⟨Z3318,Z7182,Z3318,Z3318⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z4918 u60 60) u124 124),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1494 93),Z5443,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2507 113),Z6284,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3581,(R (R Z7444 u16 16) u80 80),Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3644,(R (R Z7477 u16 16) u80 80),(R u65 Z23 65)⟩,⟨Z894,Z4953,Z894,Z894⟩,⟨(R u93 Z1531 93),(R (R Z5503 u60 60) u124 124),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2528 49),(R (R Z6324 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u72 Z174 72),Z3875,(R (R Z7807 u64 64) u104 104),(R u72 Z174 72)⟩,⟨Z1031,(R (R Z5070 u60 60) u124 124),Z1031,Z1031⟩,⟨(R u103 Z1809 103),(R (R Z5651 u60 60) u124 124),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R Z2731 u101 101),Z6544,(R Z2731 u101 101),(R Z2731 u101 101)⟩⟩,⟨⟨(R (R (R (R u72 Z404 72) u80 80) u88 88) u104 104),(R (R Z4244 u60 60) u124 124),(R (R (R (R u72 Z404 72) u80 80) u88 88) u104 104),(R (R (R (R u72 Z404 72) u80 80) u88 88) u104 104)⟩,⟨(R u24 Z1223 24),Z5209,(R u24 Z1223 24),(R u24 Z1223 24)⟩,⟨(R u106 Z2164 106),(R (R (R Z5872 u60 60) u124 124) u126 126),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z3011,(R (R Z6784 u16 16) u80 80),Z3011,Z3011⟩⟩,⟨⟨Z567,(R Z4507 u126 126),Z567,Z567⟩,⟨Z1412,Z5347,Z1412,Z1412⟩,⟨(R (R u109 (R Z2328 u101 101) 109) u110 110),(R Z6140 u104 104),(R (R u109 (R Z2328 u101 101) 109) u110 110),(R (R u109 (R Z2328 u101 101) 109) u110 110)⟩,⟨Z3375,Z7310,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3725,Z7513,(R u1 Z41 1)⟩,⟨Z936,Z4978,Z936,Z936⟩,⟨(R u93 Z1582 93),(R (R Z5539 u60 60) u124 124),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2576 49),Z6352,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z247,Z4066,Z247,Z247⟩,⟨(R u93 Z1083 93),(R Z5100 u126 126),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1831,(R (R Z5699 u60 60) u124 124),Z1831,Z1831⟩,⟨Z2796,Z6580,Z2796,Z2796⟩⟩,⟨⟨(R u106 Z489 106),(R (R Z4302 u60 60) u124 124),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1316,(R (R Z5244 u60 60) u124 124),Z1316,Z1316⟩,⟨Z2193,(R Z6000 u104 104),Z2193,Z2193⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6856 u104 104),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z605,Z4680,Z605,Z605⟩,⟨Z1445,Z5381,Z1445,Z1445⟩,⟨(R u109 Z2420 109),Z6192,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3456,(R (R Z7398 u16 16) u80 80),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z87,Z3769,(R Z7608 u104 104),Z87⟩,⟨Z985,Z5007,Z985,Z985⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R (R Z5584 u60 60) u124 124) u126 126),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2613 113),Z6416,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u72 Z287 72),(R Z4115 u126 126),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1146,Z5132,Z1146,Z1146⟩,⟨Z1859,Z5746,Z1859,Z1859⟩,⟨Z2841,(R Z6620 u104 104),Z2841,Z2841⟩⟩,⟨⟨Z513,(R (R Z4357 u60 60) u124 124),Z513,Z513⟩,⟨Z1353,Z5298,Z1353,Z1353⟩,⟨Z2236,Z6058,Z2236,Z2236⟩,⟨Z3263,(R (R Z7080 u16 16) u80 80),Z3263,Z3263⟩⟩,⟨⟨Z671,(R (R Z4727 u60 60) u124 124),Z671,Z671⟩,⟨(R u29 Z1476 29),Z5421,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R (R (R Z2485 u80 80) u104 104) u110 110),Z6244,(R (R (R Z2485 u80 80) u104 104) u110 110),(R (R (R Z2485 u80 80) u104 104) u110 110)⟩,⟨Z3503,(R (R Z7417 u16 16) u80 80),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3829,Z7748,(R u65 Z125 65)⟩,⟨(R u24 Z1002 24),(R (R Z5048 u60 60) u124 124),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u102 Z1751 102),Z5613,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2660,Z6496,Z2660,Z2660⟩⟩,⟨⟨(R u72 Z331 72),(R Z4182 u126 126),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R Z1196 u88 88),(R (R Z5187 u60 60) u124 124),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u103 Z2022 103),(R (R Z5854 u60 60) u124 124),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R (R Z2890 u88 88) u104 104),Z6680,(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨Z547,(R (R Z4460 u60 60) u124 124),Z547,Z547⟩,⟨Z1382,Z5317,Z1382,Z1382⟩,⟨(R u106 Z2272 106),Z6092,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3323,(R (R (R Z7194 u16 16) u80 80) u104 104),Z3323,Z3323⟩⟩,⟨⟨Z750,Z4925,Z750,Z750⟩,⟨(R u93 Z1498 93),Z5458,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2511 113),(R (R Z6295 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3591,(R (R Z7451 u16 16) u80 80),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3651,(R (R (R Z7482 u16 16) u64 64) u80 80),(R u65 Z28 65)⟩,⟨Z907,Z4961,Z907,Z907⟩,⟨(R u29 Z1554 29),(R (R Z5507 u60 60) u124 124),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2532 49),(R (R Z6332 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z181,Z3880,(R Z7842 u64 64),Z181⟩,⟨(R Z1038 u88 88),Z5082,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1819,(R (R Z5660 u60 60) u124 124),Z1819,Z1819⟩,⟨Z2749,Z6554,Z2749,Z2749⟩⟩,⟨⟨Z429,Z4250,Z429,Z429⟩,⟨Z1254,Z5218,Z1254,Z1254⟩,⟨(R u106 Z2172 106),Z5968,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z3025,(R (R Z6790 u16 16) u80 80),Z3025,Z3025⟩⟩,⟨⟨Z574,(R (R Z4543 u60 60) u124 124),Z574,Z574⟩,⟨Z1416,Z5353,Z1416,Z1416⟩,⟨Z2382,Z6148,Z2382,Z2382⟩,⟨Z3385,Z7317,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3733,Z7522,(R u1 Z45 1)⟩,⟨Z958,Z4986,Z958,Z958⟩,⟨(R u93 Z1592 93),(R (R Z5548 u60 60) u124 124),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2586 49),Z6376,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z4076,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u24 Z1107 24),Z5109,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1835,Z5711,Z1835,Z1835⟩,⟨(R u103 Z2816 103),Z6592,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z496,Z4313,Z496,Z496⟩,⟨Z1323,Z5253,Z1323,Z1323⟩,⟨Z2205,Z6016,Z2205,Z2205⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6883 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z613 u80 80),(R Z4687 u126 126),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1453,Z5407,Z1453,Z1453⟩,⟨(R u109 Z2424 109),(R Z6204 u104 104),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3463,(R (R (R Z7403 u16 16) u80 80) u104 104),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3793,(R Z7705 u104 104),(R u1 Z91 1)⟩,⟨(R u24 Z990 24),Z5011,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5592,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2617 113),Z6424,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u102 Z291 102),Z4123,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u24 Z1153 24),Z5144,(R u24 Z1153 24),(R u24 Z1153 24)⟩,⟨(R Z1866 u104 104),(R (R (R Z5750 u60 60) u124 124) u126 126),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u24 Z2847 24),Z6632,(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨Z524,Z4370,Z524,Z524⟩,⟨Z1357,Z5303,Z1357,Z1357⟩,⟨Z2240,Z6066,Z2240,Z2240⟩,⟨Z3310,Z7086,Z3310,Z3310⟩⟩,⟨⟨(R Z694 u16 16),(R Z4732 u126 126),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1486 93),(R Z5429 u126 126),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2492 49),Z6258,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3546,(R (R (R Z7422 u16 16) u64 64) u80 80),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3847,(R Z7769 u104 104),(R u65 Z129 65)⟩,⟨(R u24 Z1006 24),(R Z5052 u126 126),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1765,Z5638,Z1765,Z1765⟩,⟨Z2670,Z6510,Z2670,Z2670⟩⟩,⟨⟨(R u103 (R u72 Z335 72) 103),Z4188,(R u103 (R u72 Z335 72) 103),(R u103 (R u72 Z335 72) 103)⟩,⟨Z1200,(R (R Z5191 u60 60) u124 124),Z1200,Z1200⟩,⟨(R (R u103 (R Z2027 u101 101) 103) u104 104),(R Z5858 u126 126),(R (R u103 (R Z2027 u101 101) 103) u104 104),(R (R u103 (R Z2027 u101 101) 103) u104 104)⟩,⟨(R u113 Z2921 113),Z6696,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z554,Z4466,Z554,Z554⟩,⟨Z1391,(R Z5325 u126 126),Z1391,Z1391⟩,⟨(R u106 Z2279 106),Z6106,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3331,(R (R Z7200 u16 16) u80 80),Z3331,Z3331⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z4934 u60 60) u124 124),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1502 29),Z5463,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2515 113),(R (R Z6306 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3614,(R (R Z7455 u16 16) u80 80),Z3614,Z3614⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3632,(R (R (R Z7462 u16 16) u80 80) u104 104),(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4942,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1507 29),Z5472,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2521 113),(R (R Z6313 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z163 u8 8),Z3856,(R Z7798 u104 104),(R Z163 u8 8)⟩,⟨Z1018,Z5057,Z1018,Z1018⟩,⟨(R Z1791 u39 39),(R (R Z5644 u60 60) u124 124),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R Z2678 u124 124),Z6524,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u103 Z345 103),Z4214,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u24 Z1208 24),Z5198,(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨(R (R Z2055 u8 8) u39 39),(R (R Z5863 u60 60) u124 124),(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨(R (R Z2969 u42 42) u60 60),Z6766,(R (R Z2969 u42 42) u60 60),(R (R Z2969 u42 42) u60 60)⟩⟩,⟨⟨Z559,Z4494,Z559,Z559⟩,⟨Z1400,Z5335,Z1400,Z1400⟩,⟨(R u45 Z2298 45),Z6118,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3351,(R (R Z7298 u16 16) u80 80),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3689,(R (R (R Z7488 u16 16) u64 64) u80 80),(R u65 Z34 65)⟩,⟨Z926,Z4967,Z926,Z926⟩,⟨(R u29 Z1565 29),Z5522,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2553 113),(R (R Z6342 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z187,Z3886,Z187,Z187⟩,⟨(R u29 Z1044 29),Z5087,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1824,(R (R Z5669 u60 60) u124 124),Z1824,Z1824⟩,⟨(R u102 Z2770 102),Z6564,(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨Z465,Z4261,Z465,Z465⟩,⟨(R u93 Z1281 93),Z5231,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R u106 Z2183 106) u110 110),Z5978,(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨Z3044,(R Z6817 u64 64),Z3044,Z3044⟩⟩,⟨⟨Z585,Z4568,Z585,Z585⟩,⟨Z1427,Z5368,Z1427,Z1427⟩,⟨(R u45 Z2395 45),Z6164,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3422,Z7356,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3758,Z7546,(R u65 Z65 65)⟩,⟨Z968,Z4997,Z968,Z968⟩,⟨(R u24 Z1617 24),(R Z5575 u126 126),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u49 Z2591 49),Z6388,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u102 (R u72 Z277 72) 102),Z4100,(R u102 (R u72 Z277 72) 102),(R u102 (R u72 Z277 72) 102)⟩,⟨Z1138,Z5117,Z1138,Z1138⟩,⟨Z1846,Z5739,Z1846,Z1846⟩,⟨Z2828,(R Z6602 u104 104),Z2828,Z2828⟩⟩,⟨⟨(R u106 Z501 106),Z4321,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1342,Z5264,Z1342,Z1342⟩,⟨Z2220,Z6036,Z2220,Z2220⟩,⟨(R Z3235 u64 64),Z7039,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4710 u60 60) u124 124),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R Z1464 u124 124),(R (R Z5412 u60 60) u124 124),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6220,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3491,(R (R Z7408 u16 16) u80 80),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3800,(R Z7732 u64 64),(R u1 Z102 1)⟩,⟨(R u24 Z995 24),Z5020,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5598,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2647,Z6436,Z2647,Z2647⟩⟩,⟨⟨Z317,Z4148,Z317,Z317⟩,⟨Z1167,Z5156,Z1167,Z1167⟩,⟨(R u102 Z1969 102),Z5778,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u24 Z2859 24),Z6648,(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨Z539,Z4406,Z539,Z539⟩,⟨Z1365,(R Z5308 u126 126),Z1365,Z1365⟩,⟨Z2251,Z6076,Z2251,Z2251⟩,⟨(R Z3315 u124 124),Z7093,(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩,⟨⟨(R (R Z721 u80 80) u110 110),Z4911,(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨(R u93 Z1491 93),(R (R Z5440 u60 60) u124 124),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2502 49),Z6272,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3572,(R (R Z7439 u16 16) u80 80),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3639,(R (R Z7468 u16 16) u80 80),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4950 u126 126),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1527 93),Z5498,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2525 49),(R (R (R Z6320 u16 16) u80 80) u104 104),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z167 u8 8),Z3868,(R (R Z7802 u64 64) u104 104),(R Z167 u8 8)⟩,⟨Z1025,Z5062,Z1025,Z1025⟩,⟨Z1799,(R Z5648 u126 126),Z1799,Z1799⟩,⟨(R u49 Z2693 49),(R Z6538 u104 104),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R (R (R u72 Z401 72) u80 80) u104 104),Z4240,(R (R (R u72 Z401 72) u80 80) u104 104),(R (R (R u72 Z401 72) u80 80) u104 104)⟩,⟨(R u24 Z1216 24),(R Z5206 u126 126),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R u109 Z2121 109),(R Z5868 u126 126),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u106 Z2992 106),(R (R Z6780 u16 16) u80 80),(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨Z563,(R (R Z4503 u60 60) u124 124),Z563,Z563⟩,⟨Z1409,Z5341,Z1409,Z1409⟩,⟨(R u109 Z2321 109),Z6132,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3359,(R (R (R Z7306 u16 16) u64 64) u80 80),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3719,Z7494,(R u1 Z38 1)⟩,⟨Z932,Z4975,Z932,Z932⟩,⟨(R u29 Z1569 29),Z5536,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2557 113),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u1 Z207 1),Z4055,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u93 Z1076 93),Z5096,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1828,(R Z5696 u126 126),Z1828,Z1828⟩,⟨(R u102 Z2779 102),Z6574,(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨(R Z483 u42 42),Z4293,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R u93 Z1293 93),Z5237,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R u106 Z2188 106) u110 110),Z5992,(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,⟨(R Z3049 u124 124),Z6842,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z599,(R (R Z4580 u60 60) u124 124),Z599,Z599⟩,⟨Z1441,Z5378,Z1441,Z1441⟩,⟨(R u109 Z2411 109),Z6180,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3439,Z7383,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3762,(R Z7587 u64 64),(R u65 Z69 65)⟩,⟨Z980,Z5001,Z980,Z980⟩,⟨(R (R Z1653 u80 80) u88 88),Z5580,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2604 113),Z6410,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u72 Z284 72),(R (R Z4111 u60 60) u124 124),(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R Z1143 u88 88),(R Z5125 u126 126),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1853,Z5743,Z1853,Z1853⟩,⟨(R u103 Z2833 103),(R Z6612 u104 104),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u106 Z505 106),Z4330,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1349,Z5271,Z1349,Z1349⟩,⟨Z2225,Z6048,Z2225,Z2225⟩,⟨Z3259,(R (R Z7071 u16 16) u80 80),Z3259,Z3259⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R (R Z4723 u60 60) u124 124) u126 126),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1472 29),(R (R Z5416 u60 60) u124 124),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2467,(R (R Z6234 u16 16) u80 80),Z2467,Z2467⟩,⟨Z3498,(R (R Z7413 u16 16) u80 80),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3823,(R Z7741 u104 104),(R u65 Z116 65)⟩,⟨Z999,(R Z5045 u126 126),Z999,Z999⟩,⟨(R Z1735 u38 38),(R Z5606 u126 126),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R Z2652 u60 60),Z6444,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u72 Z328 72),(R (R Z4178 u60 60) u124 124),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1192,Z5182,Z1192,Z1192⟩,⟨(R (R (R u102 (R Z1974 u101 101) 102) u104 104) u110 110),(R (R Z5787 u60 60) u124 124),(R (R (R u102 (R Z1974 u101 101) 102) u104 104) u110 110),(R (R (R u102 (R Z1974 u101 101) 102) u104 104) u110 110)⟩,⟨Z2871,Z6662,Z2871,Z2871⟩⟩,⟨⟨Z544,Z4426,Z544,Z544⟩,⟨Z1376,(R Z5312 u126 126),Z1376,Z1376⟩,⟨(R (R Z2268 u42 42) u60 60),Z6086,(R (R Z2268 u42 42) u60 60),(R (R Z2268 u42 42) u60 60)⟩,⟨Z3319,(R (R Z7188 u16 16) u80 80),Z3319,Z3319⟩⟩,⟨⟨(R Z746 u16 16),(R Z4919 u126 126),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1495 93),Z5450,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2508 113),Z6288,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3582,(R (R (R Z7445 u16 16) u80 80) u104 104),Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3645,(R (R (R Z7478 u16 16) u64 64) u80 80),(R u65 Z25 65)⟩,⟨Z904,Z4955,Z904,Z904⟩,⟨(R u93 Z1532 93),(R Z5504 u126 126),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2529 49),(R (R Z6326 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u72 Z178 72),Z3877,(R Z7808 u104 104),(R u72 Z178 72)⟩,⟨Z1035,(R Z5071 u126 126),Z1035,Z1035⟩,⟨(R u103 Z1810 103),(R Z5652 u126 126),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨Z2734,Z6546,Z2734,Z2734⟩⟩,⟨⟨(R (R (R (R u72 Z405 72) u80 80) u88 88) u104 104),(R Z4246 u126 126),(R (R (R (R u72 Z405 72) u80 80) u88 88) u104 104),(R (R (R (R u72 Z405 72) u80 80) u88 88) u104 104)⟩,⟨(R u24 (R Z1224 u8 8) 24),Z5211,(R u24 (R Z1224 u8 8) 24),(R u24 (R Z1224 u8 8) 24)⟩,⟨(R u106 Z2166 106),Z5956,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z3016,(R (R (R Z6785 u16 16) u80 80) u104 104),Z3016,Z3016⟩⟩,⟨⟨Z568,Z4510,Z568,Z568⟩,⟨Z1413,(R (R Z5349 u60 60) u124 124),Z1413,Z1413⟩,⟨(R u45 Z2332 45),Z6142,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3380,Z7311,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3726,Z7515,(R u1 Z42 1)⟩,⟨Z941,Z4980,Z941,Z941⟩,⟨(R u93 Z1583 93),Z5541,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2577 49),Z6360,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z264,Z4070,Z264,Z264⟩,⟨Z1095,Z5101,Z1095,Z1095⟩,⟨Z1832,(R (R Z5702 u60 60) u124 124),Z1832,Z1832⟩,⟨Z2802,Z6584,Z2802,Z2802⟩⟩,⟨⟨Z491,(R (R Z4304 u60 60) u124 124),Z491,Z491⟩,⟨Z1317,(R Z5245 u126 126),Z1317,Z1317⟩,⟨Z2197,Z6004,Z2197,Z2197⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6857 u104 104),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z606,(R (R Z4682 u60 60) u124 124),Z606,Z606⟩,⟨Z1447,Z5403,Z1447,Z1447⟩,⟨(R u109 Z2421 109),Z6194,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3458,(R (R Z7400 u16 16) u80 80),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z88,Z3771,Z7618,Z88⟩,⟨Z986,Z5008,Z986,Z986⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R Z5585 u60 60) u124 124),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2614 113),(R Z6418 u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u102 (R u72 Z288 72) 102),(R Z4116 u126 126),(R u102 (R u72 Z288 72) 102),(R u102 (R u72 Z288 72) 102)⟩,⟨(R Z1147 u88 88),(R (R Z5135 u60 60) u124 124),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1860,(R (R Z5747 u60 60) u124 124),Z1860,Z1860⟩,⟨Z2843,(R Z6624 u104 104),Z2843,Z2843⟩⟩,⟨⟨Z518,(R (R Z4358 u60 60) u124 124),Z518,Z518⟩,⟨Z1354,(R (R Z5300 u60 60) u124 124),Z1354,Z1354⟩,⟨Z2237,Z6060,Z2237,Z2237⟩,⟨Z3298,Z7082,Z3298,Z3298⟩⟩,⟨⟨Z688,(R (R Z4728 u60 60) u124 124),Z688,Z688⟩,⟨(R u29 Z1483 29),Z5426,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R (R (R Z2487 u80 80) u104 104) u110 110),Z6252,(R (R (R Z2487 u80 80) u104 104) u110 110),(R (R (R Z2487 u80 80) u104 104) u110 110)⟩,⟨Z3505,(R (R Z7418 u16 16) u80 80),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3830,Z7749,(R u65 Z126 65)⟩,⟨Z1003,(R Z5049 u126 126),Z1003,Z1003⟩,⟨(R u106 Z1753 106),(R (R Z5614 u60 60) u124 124),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2661,Z6500,Z2661,Z2661⟩⟩,⟨⟨(R u72 Z332 72),(R Z4183 u126 126),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R Z1197 u88 88),(R Z5188 u126 126),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R (R u103 (R Z2024 u101 101) 103) u104 104),(R Z5855 u126 126),(R (R u103 (R Z2024 u101 101) 103) u104 104),(R (R u103 (R Z2024 u101 101) 103) u104 104)⟩,⟨(R (R Z2891 u88 88) u104 104),Z6690,(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨Z548,(R Z4462 u126 126),Z548,Z548⟩,⟨Z1383,Z5322,Z1383,Z1383⟩,⟨Z2273,Z6094,Z2273,Z2273⟩,⟨Z3327,(R (R Z7196 u16 16) u80 80),Z3327,Z3327⟩⟩,⟨⟨(R Z771 u80 80),Z4927,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1499 93),Z5459,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2512 113),(R (R Z6296 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3595,(R (R (R Z7452 u16 16) u64 64) u80 80),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3656,(R (R Z7484 u16 16) u80 80),(R u65 Z29 65)⟩,⟨Z920,Z4962,Z920,Z920⟩,⟨(R u29 Z1555 29),(R Z5508 u126 126),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2549 113),(R (R Z6334 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z182,Z3881,(R Z7851 u64 64),Z182⟩,⟨Z1039,Z5083,Z1039,Z1039⟩,⟨Z1820,(R Z5661 u126 126),Z1820,Z1820⟩,⟨Z2752,Z6556,Z2752,Z2752⟩⟩,⟨⟨(R u65 Z434 65),Z4253,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1255 29),(R (R Z5219 u60 60) u124 124),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u106 Z2176 106),(R (R Z5970 u16 16) u80 80),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z3037,(R (R Z6791 u16 16) u80 80),Z3037,Z3037⟩⟩,⟨⟨Z575,(R (R Z4544 u60 60) u124 124),Z575,Z575⟩,⟨Z1418,Z5357,Z1418,Z1418⟩,⟨(R u45 Z2383 45),Z6152,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3390,Z7318,Z3390,Z3390⟩⟩⟩,⟨⟨⟨Z61,Z3735,Z7524,Z61⟩,⟨Z959,Z4987,Z959,Z959⟩,⟨(R u93 Z1593 93),Z5550,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2587 49),Z6378,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z272 u38 38),Z4078,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u24 Z1108 24),Z5111,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1836,(R (R Z5714 u60 60) u124 124),Z1836,Z1836⟩,⟨(R u103 Z2819 103),Z6594,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z497,Z4314,Z497,Z497⟩,⟨Z1327,Z5254,Z1327,Z1327⟩,⟨Z2209,Z6020,Z2209,Z2209⟩,⟨(R Z3181 u64 64),Z6918,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R Z614 u80 80),(R (R Z4698 u60 60) u124 124),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1456,Z5408,Z1456,Z1456⟩,⟨Z2435,Z6210,Z2435,Z2435⟩,⟨Z3465,(R (R Z7404 u16 16) u80 80),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3794,(R (R Z7711 u64 64) u104 104),(R u1 Z92 1)⟩,⟨Z991,Z5015,Z991,Z991⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5593,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2626,Z6426,Z2626,Z2626⟩⟩,⟨⟨(R u102 Z292 102),Z4124,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u24 Z1154 24),(R (R Z5145 u60 60) u124 124),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R Z1867 u104 104),(R (R Z5751 u60 60) u124 124),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u24 Z2850 24),Z6636,(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨Z525,Z4374,Z525,Z525⟩,⟨Z1358,(R (R Z5304 u60 60) u124 124),Z1358,Z1358⟩,⟨Z2241,Z6068,Z2241,Z2241⟩,⟨(R (R Z3311 u124 124) u126 126),Z7088,(R (R Z3311 u124 124) u126 126),(R (R Z3311 u124 124) u126 126)⟩⟩,⟨⟨(R Z695 u16 16),Z4904,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1487 93),Z5432,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2493 49),Z6260,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3547,(R (R Z7434 u16 16) u80 80),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3849,(R (R Z7775 u64 64) u104 104),(R u65 Z130 65)⟩,⟨(R u24 Z1007 24),Z5053,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R Z1786 u39 39),Z5639,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨Z2673,Z6512,Z2673,Z2673⟩⟩,⟨⟨(R u103 (R u72 Z336 72) 103),Z4190,(R u103 (R u72 Z336 72) 103),(R u103 (R u72 Z336 72) 103)⟩,⟨(R u24 Z1202 24),(R Z5192 u126 126),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u103 (R Z2029 u101 101) 103),Z5859,(R u103 (R Z2029 u101 101) 103),(R u103 (R Z2029 u101 101) 103)⟩,⟨(R u113 Z2933 113),(R Z6700 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z555,Z4470,Z555,Z555⟩,⟨Z1392,Z5326,Z1392,Z1392⟩,⟨(R u106 Z2281 106),Z6108,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨Z3333,(R (R (R Z7201 u16 16) u64 64) u80 80),Z3333,Z3333⟩⟩,⟨⟨Z776,(R Z4935 u126 126),Z776,Z776⟩,⟨(R u29 Z1503 29),Z5467,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2516 113),(R (R Z6308 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3615,(R (R Z7457 u16 16) u80 80),Z3615,Z3615⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32433 ok32433)
